"""
BloodBridge — Centralized Blood Bank, Donor & Emergency Request Management System.

Architecture:
- Web framework: Python Flask (single backend module: app.py)
- Database: Amazon DynamoDB via Boto3 (with optional Local Demo fallback)
- Notifications: Amazon SNS via Boto3
- Access & Identity: AWS IAM (EC2 Instance Profile / standard credential chain via STS)
- Deployment target: Amazon EC2 (Gunicorn / Nginx / systemd)

All HTML, CSS, and JavaScript files reside inside the `templates/` folder.
"""

from __future__ import annotations

import hmac
import json
import logging
import os
import secrets
import tempfile
import threading
import uuid
from datetime import date, datetime, timedelta, timezone
from decimal import Decimal
from functools import wraps
from typing import Any

from dotenv import load_dotenv
from flask import (
    Flask,
    abort,
    flash,
    jsonify,
    redirect,
    render_template,
    request,
    session,
    url_for,
)
from werkzeug.security import check_password_hash, generate_password_hash

try:
    import boto3
    from boto3.dynamodb.conditions import Attr
    from botocore.exceptions import BotoCoreError, ClientError, NoCredentialsError

    BOTO3_AVAILABLE = True
except ImportError:  # pragma: no cover - handled gracefully if boto3 is not yet installed
    boto3 = None
    Attr = None
    BotoCoreError = Exception
    ClientError = Exception
    NoCredentialsError = Exception
    BOTO3_AVAILABLE = False


# ---------------------------------------------------------------------------
# Configuration & Constants
# ---------------------------------------------------------------------------

load_dotenv()

logging.basicConfig(
    level=os.environ.get("LOG_LEVEL", "INFO").upper(),
    format="%(asctime)s [%(levelname)s] %(name)s: %(message)s",
)
logger = logging.getLogger("bloodbridge")

BLOOD_GROUPS: tuple[str, ...] = ("A+", "A-", "B+", "B-", "AB+", "AB-", "O+", "O-")
COMPONENT_TYPES: tuple[str, ...] = (
    "Whole Blood",
    "Red Blood Cells",
    "Platelets",
    "Fresh Frozen Plasma",
)
URGENCY_LEVELS: tuple[str, ...] = ("critical", "urgent", "normal")
REQUEST_STATUSES: tuple[str, ...] = (
    "pending",
    "approved",
    "fulfilled",
    "rejected",
    "cancelled",
)
ROLES: tuple[str, ...] = ("admin", "donor", "recipient")

# Which donor blood groups can safely donate RBCs / Whole Blood to a recipient blood group
RECIPIENT_COMPATIBLE_DONORS: dict[str, tuple[str, ...]] = {
    "O-": ("O-",),
    "O+": ("O-", "O+"),
    "A-": ("O-", "A-"),
    "A+": ("O-", "O+", "A-", "A+"),
    "B-": ("O-", "B-"),
    "B+": ("O-", "O+", "B-", "B+"),
    "AB-": ("O-", "A-", "B-", "AB-"),
    "AB+": ("O-", "O+", "A-", "A+", "B-", "B+", "AB-", "AB+"),
}

# Which recipient blood groups a donor can donate to
DONOR_COMPATIBLE_RECIPIENTS: dict[str, tuple[str, ...]] = {
    "O-": ("O-", "O+", "A-", "A+", "B-", "B+", "AB-", "AB+"),
    "O+": ("O+", "A+", "B+", "AB+"),
    "A-": ("A-", "A+", "AB-", "AB+"),
    "A+": ("A+", "AB+"),
    "B-": ("B-", "B+", "AB-", "AB+"),
    "B+": ("B+", "AB+"),
    "AB-": ("AB-", "AB+"),
    "AB+": ("AB+",),
}

DONATION_COOLDOWN_DAYS = 56

# DynamoDB table names and partition keys
TABLE_DEFINITIONS: dict[str, dict[str, str]] = {
    "users": {
        "env": "DDB_USERS_TABLE",
        "default": "BloodBridge_Users",
        "pk": "user_id",
        "description": "User authentication profiles and roles (admin, donor, recipient)",
    },
    "donors": {
        "env": "DDB_DONORS_TABLE",
        "default": "BloodBridge_Donors",
        "pk": "donor_id",
        "description": "Blood donor registry, blood groups, eligibility, and availability",
    },
    "inventory": {
        "env": "DDB_INVENTORY_TABLE",
        "default": "BloodBridge_Inventory",
        "pk": "inventory_id",
        "description": "Blood unit inventory batches, thresholds, and expiry tracking",
    },
    "requests": {
        "env": "DDB_REQUESTS_TABLE",
        "default": "BloodBridge_Requests",
        "pk": "request_id",
        "description": "Emergency and routine blood requests and fulfillment tracking",
    },
    "donations": {
        "env": "DDB_DONATIONS_TABLE",
        "default": "BloodBridge_Donations",
        "pk": "donation_id",
        "description": "Donor pledges and verified blood donation records",
    },
    "notifications": {
        "env": "DDB_NOTIFICATIONS_TABLE",
        "default": "BloodBridge_Notifications",
        "pk": "notification_id",
        "description": "Amazon SNS alert broadcasts and system notification logs",
    },
}


def get_config() -> dict[str, Any]:
    """Load runtime configuration from environment variables."""
    aws_region = os.environ.get("AWS_REGION") or os.environ.get("AWS_DEFAULT_REGION") or "us-east-1"
    table_names = {
        key: os.environ.get(meta["env"], meta["default"])
        for key, meta in TABLE_DEFINITIONS.items()
    }
    return {
        "SECRET_KEY": os.environ.get("FLASK_SECRET_KEY") or "bloodbridge-dev-secret-change-in-production",
        "AWS_REGION": aws_region,
        "DYNAMODB_ENDPOINT_URL": os.environ.get("DYNAMODB_ENDPOINT_URL") or None,
        "STORAGE_PREFERENCE": (os.environ.get("BLOODBRIDGE_STORAGE") or "auto").strip().lower(),
        "LOCAL_DB_PATH": os.environ.get("BLOODBRIDGE_LOCAL_DB_PATH")
        or os.path.join(tempfile.gettempdir(), "bloodbridge_local_data.json"),
        "SNS_TOPIC_ARN": (os.environ.get("SNS_TOPIC_ARN") or "").strip(),
        "ADMIN_INVITE_CODE": os.environ.get("ADMIN_INVITE_CODE") or "BLOODBRIDGE-ADMIN",
        "TABLES": table_names,
    }


CONFIG = get_config()

app = Flask(__name__, template_folder="templates")
app.config["SECRET_KEY"] = CONFIG["SECRET_KEY"]
app.config["SESSION_COOKIE_HTTPONLY"] = True
app.config["SESSION_COOKIE_SAMESITE"] = "Lax"
app.config["PERMANENT_SESSION_LIFETIME"] = timedelta(hours=12)


# ---------------------------------------------------------------------------
# Utility & Serialization Helpers
# ---------------------------------------------------------------------------


def utc_now_iso() -> str:
    """Return current UTC timestamp in ISO-8601 format."""
    return datetime.now(timezone.utc).replace(microsecond=0).isoformat()


def today_iso() -> str:
    """Return today's date in YYYY-MM-DD format."""
    return date.today().isoformat()


def new_id(prefix: str) -> str:
    """Generate a readable unique ID for DynamoDB partition keys."""
    return f"{prefix}-{uuid.uuid4().hex[:10].upper()}"


def to_ddb_compatible(value: Any) -> Any:
    """Recursively convert floats to Decimal for Boto3 DynamoDB compatibility."""
    if isinstance(value, bool):
        return value
    if isinstance(value, float):
        return Decimal(str(value))
    if isinstance(value, dict):
        return {k: to_ddb_compatible(v) for k, v in value.items()}
    if isinstance(value, list):
        return [to_ddb_compatible(v) for v in value]
    return value


def from_ddb_compatible(value: Any) -> Any:
    """Recursively convert DynamoDB Decimals back into standard Python ints/floats."""
    if isinstance(value, Decimal):
        if value % 1 == 0:
            return int(value)
        return float(value)
    if isinstance(value, dict):
        return {k: from_ddb_compatible(v) for k, v in value.items()}
    if isinstance(value, list):
        return [from_ddb_compatible(v) for v in value]
    return value


def safe_int(raw: Any, default: int = 0, minimum: int | None = None, maximum: int | None = None) -> int:
    """Safely parse an integer within optional bounds."""
    try:
        val = int(str(raw).strip())
    except (TypeError, ValueError):
        val = default
    if minimum is not None and val < minimum:
        val = minimum
    if maximum is not None and val > maximum:
        val = maximum
    return val


def normalize_blood_group(raw: str | None) -> str:
    """Normalize blood group strings (e.g. 'o+' -> 'O+')."""
    bg = (raw or "").strip().upper()
    return bg if bg in BLOOD_GROUPS else ""


def is_expired_date(expiry_str: str | None) -> bool:
    """Return True if expiry_str (YYYY-MM-DD) is strictly before today."""
    if not expiry_str:
        return False
    try:
        exp = date.fromisoformat(expiry_str[:10])
        return exp < date.today()
    except ValueError:
        return False


def compute_donor_eligibility(
    last_donation_date: str | None,
    age: int | None = None,
    weight_kg: int | None = None,
) -> dict[str, Any]:
    """Evaluate medical and 56-day cooldown eligibility for a blood donor."""
    reasons: list[str] = []
    days_since: int | None = None
    days_remaining = 0

    if age is not None and (age < 18 or age > 65):
        reasons.append("Age must be between 18 and 65 years.")
    if weight_kg is not None and weight_kg < 50:
        reasons.append("Minimum body weight of 50 kg is required.")

    if last_donation_date:
        try:
            last_dt = date.fromisoformat(last_donation_date[:10])
            days_since = (date.today() - last_dt).days
            if days_since < 0:
                days_since = 0
            if days_since < DONATION_COOLDOWN_DAYS:
                days_remaining = DONATION_COOLDOWN_DAYS - days_since
                reasons.append(f"In {DONATION_COOLDOWN_DAYS}-day recovery period ({days_remaining} days left).")
        except ValueError:
            pass

    return {
        "eligible": len(reasons) == 0,
        "days_since": days_since,
        "days_remaining": days_remaining,
        "reasons": reasons,
    }


# ---------------------------------------------------------------------------
# Storage Layer: Amazon DynamoDB (Boto3) + Local JSON Fallback
# ---------------------------------------------------------------------------


class BloodBridgeStore:
    """
    Unified data access layer supporting:
    1) Amazon DynamoDB via Boto3 (production / EC2 IAM Role / DynamoDB Local)
    2) Local JSON store mirroring the exact 6 DynamoDB tables & partition keys
    """

    def __init__(self, config: dict[str, Any]) -> None:
        self.config = config
        self.tables_map: dict[str, str] = config["TABLES"]
        self.region: str = config["AWS_REGION"]
        self.endpoint_url: str | None = config["DYNAMODB_ENDPOINT_URL"]
        self.preference: str = config["STORAGE_PREFERENCE"]
        self.local_db_path: str = config["LOCAL_DB_PATH"]
        self._lock = threading.Lock()

        self.mode: str = "local"
        self.connection_note: str = ""
        self.ddb_resource = None
        self.ddb_client = None
        self.sns_client = None
        self.sts_client = None

        self._initialize_backend()

    def _initialize_backend(self) -> None:
        """Detect AWS connectivity or activate local demo store according to configuration."""
        if self.preference == "local":
            self.mode = "local"
            self.connection_note = "Forced Local Demo Mode via BLOODBRIDGE_STORAGE=local."
            self._ensure_local_db_seeded()
            logger.info(self.connection_note)
            return

        if not BOTO3_AVAILABLE:
            if self.preference == "aws":
                raise RuntimeError("boto3 is required when BLOODBRIDGE_STORAGE=aws.")
            self.mode = "local"
            self.connection_note = "boto3 not installed; running in Local Demo Mode."
            self._ensure_local_db_seeded()
            logger.warning(self.connection_note)
            return

        try:
            session_kwargs: dict[str, Any] = {"region_name": self.region}
            aws_session = boto3.Session(**session_kwargs)

            ddb_kwargs: dict[str, Any] = {"region_name": self.region}
            if self.endpoint_url:
                ddb_kwargs["endpoint_url"] = self.endpoint_url

            self.ddb_resource = aws_session.resource("dynamodb", **ddb_kwargs)
            self.ddb_client = aws_session.client("dynamodb", **ddb_kwargs)
            self.sns_client = aws_session.client("sns", region_name=self.region)
            self.sts_client = aws_session.client("sts", region_name=self.region)

            # Verify DynamoDB tables exist and are reachable
            missing_tables: list[str] = []
            for key, table_name in self.tables_map.items():
                try:
                    self.ddb_client.describe_table(TableName=table_name)
                except ClientError as exc:
                    err_code = exc.response.get("Error", {}).get("Code", "")
                    if err_code == "ResourceNotFoundException":
                        missing_tables.append(table_name)
                    else:
                        raise

            if missing_tables:
                msg = f"Missing DynamoDB tables: {', '.join(missing_tables)}."
                if self.preference == "aws":
                    raise RuntimeError(msg)
                self.mode = "local"
                self.connection_note = f"{msg} Falling back to Local Demo Mode."
                self._ensure_local_db_seeded()
                logger.warning(self.connection_note)
                return

            self.mode = "aws"
            self.connection_note = (
                f"Connected to Amazon DynamoDB ({self.endpoint_url or self.region})."
            )
            logger.info(self.connection_note)
            # Ensure initial blood groups exist only if inventory is completely empty in auto/aws
            if not self.scan_all("inventory"):
                seed_default_inventory(self, updated_by="system-init")

        except (NoCredentialsError, BotoCoreError, ClientError, Exception) as exc:
            if self.preference == "aws":
                logger.error("Strict AWS mode failed: %s", exc)
                raise
            self.mode = "local"
            self.connection_note = f"AWS unavailable ({exc}); running in Local Demo Mode."
            self._ensure_local_db_seeded()
            logger.warning(self.connection_note)

    # -- Local JSON store helpers --

    def _read_local_db(self) -> dict[str, dict[str, dict[str, Any]]]:
        if not os.path.exists(self.local_db_path):
            return {table_name: {} for table_name in self.tables_map.values()}
        try:
            with open(self.local_db_path, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        except (OSError, json.JSONDecodeError):
            data = {}
        for table_name in self.tables_map.values():
            data.setdefault(table_name, {})
        return data

    def _write_local_db(self, data: dict[str, dict[str, dict[str, Any]]]) -> None:
        parent = os.path.dirname(self.local_db_path)
        if parent:
            os.makedirs(parent, exist_ok=True)
        tmp_path = f"{self.local_db_path}.tmp"
        with open(tmp_path, "w", encoding="utf-8") as fh:
            json.dump(data, fh, indent=2)
        os.replace(tmp_path, self.local_db_path)

    def _ensure_local_db_seeded(self) -> None:
        with self._lock:
            db = self._read_local_db()
            users_table = self.tables_map["users"]
            inventory_table = self.tables_map["inventory"]
            if db.get(users_table) or db.get(inventory_table):
                return
        seed_local_demo_data(self)

    # -- Unified CRUD API --

    def scan_all(self, logical_table: str) -> list[dict[str, Any]]:
        """Retrieve all items from a logical table."""
        table_name = self.tables_map[logical_table]
        if self.mode == "aws" and self.ddb_resource is not None:
            table = self.ddb_resource.Table(table_name)
            items: list[dict[str, Any]] = []
            response = table.scan()
            items.extend(response.get("Items", []))
            while "LastEvaluatedKey" in response:
                response = table.scan(ExclusiveStartKey=response["LastEvaluatedKey"])
                items.extend(response.get("Items", []))
            return [from_ddb_compatible(item) for item in items]

        with self._lock:
            db = self._read_local_db()
            return [dict(item) for item in db[table_name].values()]

    def get_item(self, logical_table: str, key_value: str) -> dict[str, Any] | None:
        """Fetch a single item by its partition key."""
        if not key_value:
            return None
        table_name = self.tables_map[logical_table]
        pk = TABLE_DEFINITIONS[logical_table]["pk"]

        if self.mode == "aws" and self.ddb_resource is not None:
            table = self.ddb_resource.Table(table_name)
            resp = table.get_item(Key={pk: key_value})
            item = resp.get("Item")
            return from_ddb_compatible(item) if item else None

        with self._lock:
            db = self._read_local_db()
            item = db[table_name].get(key_value)
            return dict(item) if item else None

    def put_item(self, logical_table: str, item: dict[str, Any]) -> dict[str, Any]:
        """Insert or replace an item in the logical table."""
        table_name = self.tables_map[logical_table]
        pk = TABLE_DEFINITIONS[logical_table]["pk"]
        if pk not in item:
            raise ValueError(f"Item for '{logical_table}' is missing partition key '{pk}'.")

        if self.mode == "aws" and self.ddb_resource is not None:
            table = self.ddb_resource.Table(table_name)
            table.put_item(Item=to_ddb_compatible(item))
            return from_ddb_compatible(item)

        with self._lock:
            db = self._read_local_db()
            db[table_name][str(item[pk])] = dict(item)
            self._write_local_db(db)
            return dict(item)

    def update_fields(
        self, logical_table: str, key_value: str, updates: dict[str, Any]
    ) -> dict[str, Any] | None:
        """Update specific attributes on an existing item by partition key."""
        table_name = self.tables_map[logical_table]
        pk = TABLE_DEFINITIONS[logical_table]["pk"]

        if self.mode == "aws" and self.ddb_resource is not None:
            table = self.ddb_resource.Table(table_name)
            expr_names: dict[str, str] = {}
            expr_values: dict[str, Any] = {}
            set_clauses: list[str] = []
            for idx, (field_name, field_val) in enumerate(updates.items()):
                name_ph = f"#f{idx}"
                val_ph = f":v{idx}"
                expr_names[name_ph] = field_name
                expr_values[val_ph] = to_ddb_compatible(field_val)
                set_clauses.append(f"{name_ph} = {val_ph}")

            resp = table.update_item(
                Key={pk: key_value},
                UpdateExpression="SET " + ", ".join(set_clauses),
                ExpressionAttributeNames=expr_names,
                ExpressionAttributeValues=expr_values,
                ReturnValues="ALL_NEW",
            )
            attrs = resp.get("Attributes")
            return from_ddb_compatible(attrs) if attrs else None

        with self._lock:
            db = self._read_local_db()
            existing = db[table_name].get(key_value)
            if not existing:
                return None
            existing.update(updates)
            db[table_name][key_value] = existing
            self._write_local_db(db)
            return dict(existing)

    def delete_item(self, logical_table: str, key_value: str) -> bool:
        """Delete an item by partition key."""
        table_name = self.tables_map[logical_table]
        pk = TABLE_DEFINITIONS[logical_table]["pk"]

        if self.mode == "aws" and self.ddb_resource is not None:
            table = self.ddb_resource.Table(table_name)
            table.delete_item(Key={pk: key_value})
            return True

        with self._lock:
            db = self._read_local_db()
            existed = key_value in db[table_name]
            db[table_name].pop(key_value, None)
            self._write_local_db(db)
            return existed

    def find_user_by_email(self, email: str) -> dict[str, Any] | None:
        """Find a user record by normalized lowercase email."""
        normalized = email.strip().lower()
        if not normalized:
            return None

        if self.mode == "aws" and self.ddb_resource is not None and Attr is not None:
            table = self.ddb_resource.Table(self.tables_map["users"])
            resp = table.scan(FilterExpression=Attr("email").eq(normalized))
            items = resp.get("Items", [])
            while not items and "LastEvaluatedKey" in resp:
                resp = table.scan(
                    FilterExpression=Attr("email").eq(normalized),
                    ExclusiveStartKey=resp["LastEvaluatedKey"],
                )
                items = resp.get("Items", [])
            return from_ddb_compatible(items[0]) if items else None

        for user in self.scan_all("users"):
            if str(user.get("email", "")).strip().lower() == normalized:
                return user
        return None

    def find_donor_by_user_id(self, user_id: str) -> dict[str, Any] | None:
        """Find a donor profile linked to a user account."""
        if not user_id:
            return None
        if self.mode == "aws" and self.ddb_resource is not None and Attr is not None:
            table = self.ddb_resource.Table(self.tables_map["donors"])
            resp = table.scan(FilterExpression=Attr("user_id").eq(user_id))
            items = resp.get("Items", [])
            while not items and "LastEvaluatedKey" in resp:
                resp = table.scan(
                    FilterExpression=Attr("user_id").eq(user_id),
                    ExclusiveStartKey=resp["LastEvaluatedKey"],
                )
                items = resp.get("Items", [])
            return from_ddb_compatible(items[0]) if items else None

        for donor in self.scan_all("donors"):
            if donor.get("user_id") == user_id:
                return donor
        return None


# ---------------------------------------------------------------------------
# Seeding Helpers
# ---------------------------------------------------------------------------


def seed_default_inventory(data_store: BloodBridgeStore, updated_by: str = "system") -> int:
    """Seed baseline records for all 8 blood groups into BloodBridge_Inventory if empty."""
    existing = data_store.scan_all("inventory")
    if existing:
        return 0

    now = utc_now_iso()
    default_expiry = (date.today() + timedelta(days=35)).isoformat()
    initial_units = {
        "O+": 18,
        "O-": 6,
        "A+": 15,
        "A-": 5,
        "B+": 12,
        "B-": 4,
        "AB+": 7,
        "AB-": 3,
    }
    created = 0
    for bg in BLOOD_GROUPS:
        item = {
            "inventory_id": f"INV-{bg.replace('+', 'POS').replace('-', 'NEG')}-MAIN",
            "blood_group": bg,
            "component_type": "Whole Blood",
            "blood_bank_name": "Central BloodBridge Bank",
            "city": "Metro Central",
            "units_available": initial_units[bg] if data_store.mode == "local" else 0,
            "min_threshold": 5,
            "expiry_date": default_expiry,
            "updated_by": updated_by,
            "created_at": now,
            "updated_at": now,
        }
        data_store.put_item("inventory", item)
        created += 1
    return created


def seed_local_demo_data(data_store: BloodBridgeStore) -> None:
    """Populate realistic sample records for Local Demo Mode only."""
    now = utc_now_iso()
    expiry_soon = (date.today() + timedelta(days=20)).isoformat()
    expiry_later = (date.today() + timedelta(days=38)).isoformat()

    # 1. Demo Users (Admin, Donor, Recipient)
    admin_id = "USR-DEMO-ADMIN"
    donor_user_id = "USR-DEMO-DONOR"
    recipient_user_id = "USR-DEMO-RECIP"

    demo_users = [
        {
            "user_id": admin_id,
            "full_name": "Dr. Maya Lin",
            "email": "admin@bloodbridge.org",
            "password_hash": generate_password_hash("Admin@123"),
            "role": "admin",
            "phone": "+1-555-0100",
            "city": "Metro Central",
            "hospital_name": "Central BloodBridge Bank",
            "status": "active",
            "created_at": now,
            "updated_at": now,
        },
        {
            "user_id": donor_user_id,
            "full_name": "Arjun Mehta",
            "email": "donor@bloodbridge.org",
            "password_hash": generate_password_hash("Donor@123"),
            "role": "donor",
            "phone": "+1-555-0142",
            "city": "Metro Central",
            "hospital_name": "",
            "status": "active",
            "created_at": now,
            "updated_at": now,
        },
        {
            "user_id": recipient_user_id,
            "full_name": "St. Jude Emergency Desk",
            "email": "recipient@bloodbridge.org",
            "password_hash": generate_password_hash("Recipient@123"),
            "role": "recipient",
            "phone": "+1-555-0199",
            "city": "Metro Central",
            "hospital_name": "St. Jude Trauma Center",
            "status": "active",
            "created_at": now,
            "updated_at": now,
        },
    ]
    for user in demo_users:
        data_store.put_item("users", user)

    # 2. Demo Donors
    eligible_old_date = (date.today() - timedelta(days=95)).isoformat()
    recent_cooldown_date = (date.today() - timedelta(days=18)).isoformat()
    demo_donors = [
        {
            "donor_id": "DON-DEMO-001",
            "user_id": donor_user_id,
            "full_name": "Arjun Mehta",
            "email": "donor@bloodbridge.org",
            "phone": "+1-555-0142",
            "blood_group": "O-",
            "age": 29,
            "weight_kg": 72,
            "city": "Metro Central",
            "address": "420 Oak Avenue",
            "availability_status": "available",
            "last_donation_date": eligible_old_date,
            "total_donations": 6,
            "medical_eligible": True,
            "sns_subscribed": True,
            "notes": "Universal donor; responds rapidly to trauma alerts.",
            "created_at": now,
            "updated_at": now,
        },
        {
            "donor_id": "DON-DEMO-002",
            "user_id": "",
            "full_name": "Elena Rostova",
            "email": "elena.r@example.org",
            "phone": "+1-555-0167",
            "blood_group": "A+",
            "age": 34,
            "weight_kg": 64,
            "city": "Northside",
            "address": "88 Pine Street",
            "availability_status": "available",
            "last_donation_date": eligible_old_date,
            "total_donations": 4,
            "medical_eligible": True,
            "sns_subscribed": True,
            "notes": "Registered at regional camp.",
            "created_at": now,
            "updated_at": now,
        },
        {
            "donor_id": "DON-DEMO-003",
            "user_id": "",
            "full_name": "Marcus Vance",
            "email": "marcus.v@example.org",
            "phone": "+1-555-0183",
            "blood_group": "B-",
            "age": 41,
            "weight_kg": 80,
            "city": "Metro Central",
            "address": "15 Harbor Blvd",
            "availability_status": "cooldown",
            "last_donation_date": recent_cooldown_date,
            "total_donations": 9,
            "medical_eligible": False,
            "sns_subscribed": False,
            "notes": "Donated recently; in 56-day recovery window.",
            "created_at": now,
            "updated_at": now,
        },
    ]
    for donor in demo_donors:
        data_store.put_item("donors", donor)

    # 3. Demo Inventory
    seed_default_inventory(data_store, updated_by="Dr. Maya Lin")
    data_store.put_item(
        "inventory",
        {
            "inventory_id": "INV-OPOS-NORTH",
            "blood_group": "O+",
            "component_type": "Red Blood Cells",
            "blood_bank_name": "Northside Trauma Annex",
            "city": "Northside",
            "units_available": 9,
            "min_threshold": 4,
            "expiry_date": expiry_soon,
            "updated_by": "Dr. Maya Lin",
            "created_at": now,
            "updated_at": now,
        },
    )
    # Deliberately set AB- low stock (2 < threshold 5) so admin low-stock alert showcases cleanly
    data_store.update_fields(
        "inventory",
        "INV-ABNEG-MAIN",
        {"units_available": 2, "expiry_date": expiry_later, "updated_at": now},
    )

    # 4. Demo Emergency Requests
    demo_requests = [
        {
            "request_id": "REQ-DEMO-101",
            "recipient_user_id": recipient_user_id,
            "requester_name": "St. Jude Emergency Desk",
            "patient_name": "Patient #4092 (Trauma ICU)",
            "contact_phone": "+1-555-0199",
            "contact_email": "recipient@bloodbridge.org",
            "hospital_name": "St. Jude Trauma Center",
            "city": "Metro Central",
            "blood_group": "O-",
            "component_type": "Whole Blood",
            "units_requested": 3,
            "units_fulfilled": 0,
            "urgency": "critical",
            "status": "pending",
            "medical_reason": "Emergency trauma surgery — immediate transfusion required.",
            "assigned_donor_id": "",
            "assigned_donor_name": "",
            "admin_notes": "",
            "sns_alert_sent": True,
            "sns_message_id": "demo-sns-msg-001",
            "created_at": now,
            "updated_at": now,
        },
        {
            "request_id": "REQ-DEMO-102",
            "recipient_user_id": recipient_user_id,
            "requester_name": "St. Jude Emergency Desk",
            "patient_name": "Patient #3814 (Oncology)",
            "contact_phone": "+1-555-0199",
            "contact_email": "recipient@bloodbridge.org",
            "hospital_name": "St. Jude Trauma Center",
            "city": "Metro Central",
            "blood_group": "A+",
            "component_type": "Red Blood Cells",
            "units_requested": 2,
            "units_fulfilled": 2,
            "urgency": "urgent",
            "status": "fulfilled",
            "medical_reason": "Scheduled hematology support.",
            "assigned_donor_id": "DON-DEMO-002",
            "assigned_donor_name": "Elena Rostova",
            "admin_notes": "Fulfilled from Central BloodBridge Bank stock.",
            "sns_alert_sent": True,
            "sns_message_id": "demo-sns-msg-002",
            "created_at": now,
            "updated_at": now,
        },
    ]
    for req in demo_requests:
        data_store.put_item("requests", req)

    # 5. Demo Donations
    data_store.put_item(
        "donations",
        {
            "donation_id": "DONLOG-DEMO-001",
            "donor_id": "DON-DEMO-001",
            "donor_name": "Arjun Mehta",
            "blood_group": "O-",
            "units_donated": 1,
            "donation_type": "voluntary",
            "linked_request_id": "",
            "blood_bank_name": "Central BloodBridge Bank",
            "city": "Metro Central",
            "donation_date": eligible_old_date,
            "status": "completed",
            "verified_by": "Dr. Maya Lin",
            "notes": "Routine whole blood donation.",
            "created_at": now,
            "updated_at": now,
        },
    )

    # 6. Demo Notification Log
    data_store.put_item(
        "notifications",
        {
            "notification_id": "NOTIF-DEMO-001",
            "event_type": "emergency_request",
            "subject": "[CRITICAL] BloodBridge Alert: 3 units of O- needed at St. Jude Trauma Center",
            "message": "Emergency O- Whole Blood request (REQ-DEMO-101) logged for Metro Central.",
            "target_blood_group": "O-",
            "related_request_id": "REQ-DEMO-101",
            "delivery_status": "local_simulated",
            "sns_message_id": "demo-sns-msg-001",
            "triggered_by": "St. Jude Emergency Desk",
            "created_at": now,
        },
    )


store = BloodBridgeStore(CONFIG)


# ---------------------------------------------------------------------------
# AWS Integration Services (IAM / STS, DynamoDB Health, Amazon SNS)
# ---------------------------------------------------------------------------


def get_aws_identity() -> dict[str, Any]:
    """Query AWS STS GetCallerIdentity to verify IAM role / credentials."""
    if not BOTO3_AVAILABLE or store.sts_client is None:
        return {
            "status": "unavailable",
            "mode": store.mode,
            "message": "STS client not initialized (Local Demo Mode).",
        }
    try:
        ident = store.sts_client.get_caller_identity()
        return {
            "status": "connected",
            "account": ident.get("Account", ""),
            "arn": ident.get("Arn", ""),
            "user_id": ident.get("UserId", ""),
            "region": store.region,
        }
    except (NoCredentialsError, BotoCoreError, ClientError) as exc:
        return {
            "status": "error",
            "message": str(exc),
            "region": store.region,
        }


def check_dynamodb_tables_health() -> list[dict[str, Any]]:
    """Inspect health and item counts for all 6 BloodBridge DynamoDB tables."""
    results: list[dict[str, Any]] = []
    for logical_name, meta in TABLE_DEFINITIONS.items():
        table_name = CONFIG["TABLES"][logical_name]
        entry: dict[str, Any] = {
            "logical_name": logical_name,
            "table_name": table_name,
            "partition_key": meta["pk"],
            "description": meta["description"],
            "status": "LOCAL_DEMO",
            "item_count": 0,
            "error": "",
        }
        if store.mode == "aws" and store.ddb_client is not None:
            try:
                desc = store.ddb_client.describe_table(TableName=table_name)["Table"]
                entry["status"] = desc.get("TableStatus", "UNKNOWN")
                entry["item_count"] = desc.get("ItemCount", 0)
            except (ClientError, BotoCoreError) as exc:
                entry["status"] = "ERROR"
                entry["error"] = str(exc)
        else:
            entry["item_count"] = len(store.scan_all(logical_name))
        results.append(entry)
    return results


def get_sns_topic_status() -> dict[str, Any]:
    """Return Amazon SNS configuration and topic attributes."""
    topic_arn = CONFIG["SNS_TOPIC_ARN"]
    if not topic_arn:
        return {
            "configured": False,
            "status": "not_configured",
            "topic_arn": "",
            "message": "Set SNS_TOPIC_ARN environment variable to enable live Amazon SNS broadcasts.",
        }
    if not BOTO3_AVAILABLE or store.sns_client is None:
        return {
            "configured": True,
            "status": "local_mode",
            "topic_arn": topic_arn,
            "message": "SNS_TOPIC_ARN set; running in Local Demo Mode so publishes are logged locally.",
        }
    try:
        attrs = store.sns_client.get_topic_attributes(TopicArn=topic_arn).get("Attributes", {})
        return {
            "configured": True,
            "status": "connected",
            "topic_arn": topic_arn,
            "display_name": attrs.get("DisplayName", "BloodBridge"),
            "subscriptions_confirmed": attrs.get("SubscriptionsConfirmed", "0"),
            "subscriptions_pending": attrs.get("SubscriptionsPending", "0"),
        }
    except (NoCredentialsError, ClientError, BotoCoreError) as exc:
        return {
            "configured": True,
            "status": "error",
            "topic_arn": topic_arn,
            "message": str(exc),
        }


def publish_sns_alert(
    subject: str,
    message: str,
    event_type: str,
    target_blood_group: str = "",
    related_request_id: str = "",
    triggered_by: str = "system",
) -> dict[str, Any]:
    """
    Publish an emergency or status alert to Amazon SNS (when configured and AWS-active)
    and persist an audit record inside BloodBridge_Notifications.
    """
    topic_arn = CONFIG["SNS_TOPIC_ARN"]
    delivery_status = "local_simulated"
    sns_message_id = ""
    error_detail = ""

    # SNS subjects are capped at 100 characters
    clean_subject = (subject or "BloodBridge Alert").strip()[:100]

    if store.mode == "aws" and topic_arn and BOTO3_AVAILABLE and store.sns_client is not None:
        try:
            resp = store.sns_client.publish(
                TopicArn=topic_arn,
                Subject=clean_subject,
                Message=message,
                MessageAttributes={
                    "blood_group": {
                        "DataType": "String",
                        "StringValue": target_blood_group or "ALL",
                    },
                    "event_type": {
                        "DataType": "String",
                        "StringValue": event_type,
                    },
                },
            )
            sns_message_id = resp.get("MessageId", "")
            delivery_status = "sent_via_sns"
        except (NoCredentialsError, ClientError, BotoCoreError) as exc:
            delivery_status = "sns_error"
            error_detail = str(exc)
            logger.error("SNS publish failed: %s", exc)
    elif store.mode == "aws" and not topic_arn:
        delivery_status = "skipped_no_topic_arn"

    notif = {
        "notification_id": new_id("NOTIF"),
        "event_type": event_type,
        "subject": clean_subject,
        "message": message + (f" [SNS Error: {error_detail}]" if error_detail else ""),
        "target_blood_group": target_blood_group,
        "related_request_id": related_request_id,
        "delivery_status": delivery_status,
        "sns_message_id": sns_message_id,
        "triggered_by": triggered_by,
        "created_at": utc_now_iso(),
    }
    store.put_item("notifications", notif)
    return notif


def subscribe_email_to_sns(email: str) -> tuple[bool, str]:
    """Subscribe an email address to the configured Amazon SNS topic."""
    topic_arn = CONFIG["SNS_TOPIC_ARN"]
    if not topic_arn:
        return False, "SNS_TOPIC_ARN is not configured in environment variables."
    if store.mode != "aws" or store.sns_client is None:
        return False, "Live SNS subscriptions require AWS mode with active IAM credentials."
    try:
        store.sns_client.subscribe(
            TopicArn=topic_arn,
            Protocol="email",
            Endpoint=email.strip(),
        )
        return True, f"Confirmation email sent via Amazon SNS to {email}. Check inbox to confirm."
    except (ClientError, BotoCoreError) as exc:
        return False, f"SNS subscribe failed: {exc}"


# ---------------------------------------------------------------------------
# Domain Logic (Inventory, Matching, Donations)
# ---------------------------------------------------------------------------


def aggregate_inventory(items: list[dict[str, Any]]) -> dict[str, Any]:
    """Summarize total units, non-expired units, and stock health across all 8 blood groups."""
    summary: dict[str, dict[str, Any]] = {
        bg: {
            "blood_group": bg,
            "units_available": 0,
            "min_threshold": 0,
            "batches": 0,
            "expired_units": 0,
            "status": "out_of_stock",
        }
        for bg in BLOOD_GROUPS
    }
    total_units = 0
    low_stock_groups: list[str] = []

    for item in items:
        bg = item.get("blood_group", "")
        if bg not in summary:
            continue
        units = safe_int(item.get("units_available"), default=0, minimum=0)
        threshold = safe_int(item.get("min_threshold"), default=5, minimum=0)
        expired = is_expired_date(item.get("expiry_date"))

        summary[bg]["batches"] += 1
        summary[bg]["min_threshold"] = max(summary[bg]["min_threshold"], threshold)
        if expired:
            summary[bg]["expired_units"] += units
        else:
            summary[bg]["units_available"] += units
            total_units += units

    for bg, info in summary.items():
        if info["batches"] == 0:
            info["min_threshold"] = 5
        avail = info["units_available"]
        if avail <= 0:
            info["status"] = "out_of_stock"
            low_stock_groups.append(bg)
        elif avail <= info["min_threshold"]:
            info["status"] = "low_stock"
            low_stock_groups.append(bg)
        else:
            info["status"] = "adequate"

    return {
        "by_group": summary,
        "ordered": [summary[bg] for bg in BLOOD_GROUPS],
        "total_units": total_units,
        "low_stock_groups": low_stock_groups,
    }


def get_compatible_stock_for_group(
    recipient_group: str, inventory_items: list[dict[str, Any]]
) -> dict[str, Any]:
    """Compute exact-match units and total compatible units available for a blood group."""
    compatible_groups = RECIPIENT_COMPATIBLE_DONORS.get(recipient_group, (recipient_group,))
    exact_units = 0
    compatible_units = 0
    breakdown: dict[str, int] = {bg: 0 for bg in compatible_groups}

    for item in inventory_items:
        bg = item.get("blood_group", "")
        if bg not in compatible_groups or is_expired_date(item.get("expiry_date")):
            continue
        units = safe_int(item.get("units_available"), default=0, minimum=0)
        if units <= 0:
            continue
        compatible_units += units
        breakdown[bg] = breakdown.get(bg, 0) + units
        if bg == recipient_group:
            exact_units += units

    return {
        "exact_units": exact_units,
        "compatible_units": compatible_units,
        "compatible_groups": list(compatible_groups),
        "breakdown": breakdown,
    }


def deduct_blood_units(
    target_blood_group: str,
    units_needed: int,
    allow_compatible: bool = False,
    updated_by: str = "admin",
) -> tuple[bool, str, list[str]]:
    """
    Safely deduct requested units from BloodBridge_Inventory (earliest expiry first).
    Checks availability before applying any updates to avoid partial deduction on failure.
    """
    if units_needed <= 0:
        return False, "Units to fulfill must be greater than zero.", []

    all_items = store.scan_all("inventory")
    compatible_order = (
        [target_blood_group]
        + [bg for bg in RECIPIENT_COMPATIBLE_DONORS.get(target_blood_group, ()) if bg != target_blood_group]
        if allow_compatible
        else [target_blood_group]
    )

    candidates: list[dict[str, Any]] = []
    for bg in compatible_order:
        group_batches = [
            item
            for item in all_items
            if item.get("blood_group") == bg
            and not is_expired_date(item.get("expiry_date"))
            and safe_int(item.get("units_available"), 0, minimum=0) > 0
        ]
        # Prefer earliest expiring usable batches (FEFO)
        group_batches.sort(key=lambda b: b.get("expiry_date") or "9999-12-31")
        candidates.extend(group_batches)

    available_total = sum(safe_int(b.get("units_available"), 0, minimum=0) for b in candidates)
    if available_total < units_needed:
        scope = "compatible" if allow_compatible else f"exact {target_blood_group}"
        return (
            False,
            f"Insufficient {scope} stock: requested {units_needed} units, only {available_total} available.",
            [],
        )

    remaining = units_needed
    deduction_notes: list[str] = []
    now = utc_now_iso()

    for batch in candidates:
        if remaining <= 0:
            break
        batch_units = safe_int(batch.get("units_available"), 0, minimum=0)
        take = min(batch_units, remaining)
        new_units = batch_units - take
        store.update_fields(
            "inventory",
            batch["inventory_id"],
            {
                "units_available": new_units,
                "updated_by": updated_by,
                "updated_at": now,
            },
        )
        deduction_notes.append(f"{take}u {batch['blood_group']} ({batch.get('blood_bank_name', 'Bank')})")
        remaining -= take

    return True, f"Deducted {', '.join(deduction_notes)}.", deduction_notes


def add_units_from_donation(
    blood_group: str,
    units: int,
    blood_bank_name: str,
    city: str,
    verified_by: str,
) -> dict[str, Any]:
    """Increment matching inventory batch or create a fresh Whole Blood batch upon verified donation."""
    now = utc_now_iso()
    all_items = store.scan_all("inventory")
    matching = [
        item
        for item in all_items
        if item.get("blood_group") == blood_group
        and item.get("component_type", "Whole Blood") == "Whole Blood"
        and not is_expired_date(item.get("expiry_date"))
    ]

    if matching:
        # Add to the primary matching batch (or newest expiry)
        matching.sort(key=lambda b: b.get("expiry_date") or "", reverse=True)
        target = matching[0]
        new_total = safe_int(target.get("units_available"), 0, minimum=0) + units
        updated = store.update_fields(
            "inventory",
            target["inventory_id"],
            {
                "units_available": new_total,
                "updated_by": verified_by,
                "updated_at": now,
            },
        )
        return updated or target

    new_batch = {
        "inventory_id": new_id("INV"),
        "blood_group": blood_group,
        "component_type": "Whole Blood",
        "blood_bank_name": blood_bank_name or "Central BloodBridge Bank",
        "city": city or "Metro Central",
        "units_available": units,
        "min_threshold": 5,
        "expiry_date": (date.today() + timedelta(days=42)).isoformat(),
        "updated_by": verified_by,
        "created_at": now,
        "updated_at": now,
    }
    return store.put_item("inventory", new_batch)


def check_and_alert_low_stock(blood_group: str, triggered_by: str) -> None:
    """Emit an SNS shortage notification if a blood group falls at or below threshold."""
    inv_summary = aggregate_inventory(store.scan_all("inventory"))
    info = inv_summary["by_group"].get(blood_group)
    if not info:
        return
    if info["status"] in ("low_stock", "out_of_stock"):
        label = "OUT OF STOCK" if info["status"] == "out_of_stock" else "LOW STOCK"
        publish_sns_alert(
            subject=f"[{label}] BloodBridge Inventory Alert: {blood_group}",
            message=(
                f"Blood group {blood_group} is currently {label} "
                f"({info['units_available']} units remaining; threshold: {info['min_threshold']}). "
                f"Immediate donor mobilization recommended."
            ),
            event_type="low_stock_alert",
            target_blood_group=blood_group,
            triggered_by=triggered_by,
        )


# ---------------------------------------------------------------------------
# Security, CSRF & Role-Based Access Control
# ---------------------------------------------------------------------------


def get_csrf_token() -> str:
    """Return or generate a per-session CSRF token."""
    token = session.get("_csrf_token")
    if not token:
        token = secrets.token_hex(24)
        session["_csrf_token"] = token
    return token


@app.before_request
def enforce_csrf_and_load_user() -> None:
    """Validate CSRF tokens on state-changing POST forms and ensure session consistency."""
    if request.method in ("POST", "PUT", "PATCH", "DELETE"):
        expected = session.get("_csrf_token", "")
        submitted = request.form.get("csrf_token") or request.headers.get("X-CSRF-Token", "")
        if not expected or not submitted or not hmac.compare_digest(expected, submitted):
            flash("Your session form expired. Please try submitting again.", "warning")
            abort(400)


@app.after_request
def add_security_headers(response):
    """Attach standard HTTP security headers."""
    response.headers.setdefault("X-Content-Type-Options", "nosniff")
    response.headers.setdefault("X-Frame-Options", "SAMEORIGIN")
    response.headers.setdefault("Referrer-Policy", "strict-origin-when-cross-origin")
    return response


def current_user() -> dict[str, Any] | None:
    """Fetch the authenticated user's record from session and data store."""
    user_id = session.get("user_id")
    if not user_id:
        return None
    user = store.get_item("users", user_id)
    if not user:
        session.clear()
        return None
    return user


def login_required(view_func):
    """Require an authenticated user session."""

    @wraps(view_func)
    def wrapped(*args, **kwargs):
        if not current_user():
            flash("Please sign in to access BloodBridge.", "warning")
            return redirect(url_for("login", next=request.path))
        return view_func(*args, **kwargs)

    return wrapped


def roles_required(*allowed_roles: str):
    """Require an authenticated user holding one of the permitted roles."""

    def decorator(view_func):
        @wraps(view_func)
        def wrapped(*args, **kwargs):
            user = current_user()
            if not user:
                flash("Please sign in to continue.", "warning")
                return redirect(url_for("login", next=request.path))
            if user.get("role") not in allowed_roles:
                flash("Access denied: your account role cannot perform this action.", "danger")
                return redirect(url_for("dashboard"))
            return view_func(*args, **kwargs)

        return wrapped

    return decorator


@app.context_processor
def inject_template_globals() -> dict[str, Any]:
    """Provide common context variables to every Jinja2 template."""
    user = current_user()
    return {
        "csrf_token": get_csrf_token,
        "auth_user": user,
        "blood_groups": BLOOD_GROUPS,
        "component_types": COMPONENT_TYPES,
        "storage_mode": store.mode,
        "aws_region": store.region,
        "sns_configured": bool(CONFIG["SNS_TOPIC_ARN"]),
        "compatibility_map": RECIPIENT_COMPATIBLE_DONORS,
        "donor_compatibility_map": DONOR_COMPATIBLE_RECIPIENTS,
    }


# ---------------------------------------------------------------------------
# Public & Authentication Routes
# ---------------------------------------------------------------------------


@app.route("/")
def index():
    """Public landing page showing live blood stock summary and active emergency banners."""
    inv_items = store.scan_all("inventory")
    inv_summary = aggregate_inventory(inv_items)
    all_requests = store.scan_all("requests")
    active_emergencies = [
        req
        for req in all_requests
        if req.get("status") in ("pending", "approved") and req.get("urgency") in ("critical", "urgent")
    ]
    active_emergencies.sort(key=lambda r: (0 if r.get("urgency") == "critical" else 1, r.get("created_at", "")))

    donors = store.scan_all("donors")
    available_donors_count = sum(1 for d in donors if d.get("availability_status") == "available")

    return render_template(
        "index.html",
        inv_summary=inv_summary,
        active_emergencies=active_emergencies[:4],
        total_donors=len(donors),
        available_donors=available_donors_count,
        fulfilled_count=sum(1 for r in all_requests if r.get("status") == "fulfilled"),
    )


@app.route("/login", methods=["GET", "POST"])
def login():
    """Sign in an Administrator, Donor, or Recipient."""
    if current_user():
        return redirect(url_for("dashboard"))

    if request.method == "POST":
        email = (request.form.get("email") or "").strip().lower()
        password = request.form.get("password") or ""

        user = store.find_user_by_email(email)
        if not user or not check_password_hash(user.get("password_hash", ""), password):
            flash("Invalid email address or password.", "danger")
            return render_template("login.html", prefill_email=email)

        if user.get("status", "active") != "active":
            flash("This account is inactive. Contact a blood bank administrator.", "danger")
            return render_template("login.html", prefill_email=email)

        session.clear()
        session["user_id"] = user["user_id"]
        session["user_role"] = user["role"]
        session["user_name"] = user["full_name"]
        session["_csrf_token"] = secrets.token_hex(24)
        session.permanent = True

        flash(f"Welcome back, {user['full_name']}!", "success")
        next_url = request.args.get("next")
        if next_url and next_url.startswith("/"):
            return redirect(next_url)
        return redirect(url_for("dashboard"))

    return render_template("login.html", prefill_email="")


@app.route("/register", methods=["GET", "POST"])
def register():
    """Register a new Donor, Recipient, or Administrator account."""
    if current_user():
        return redirect(url_for("dashboard"))

    if request.method == "POST":
        full_name = (request.form.get("full_name") or "").strip()
        email = (request.form.get("email") or "").strip().lower()
        password = request.form.get("password") or ""
        confirm_password = request.form.get("confirm_password") or ""
        role = (request.form.get("role") or "donor").strip().lower()
        phone = (request.form.get("phone") or "").strip()
        city = (request.form.get("city") or "").strip()
        hospital_name = (request.form.get("hospital_name") or "").strip()
        admin_code = (request.form.get("admin_invite_code") or "").strip()

        # Donor-specific fields
        blood_group = normalize_blood_group(request.form.get("blood_group"))
        age = safe_int(request.form.get("age"), default=25, minimum=18, maximum=65)
        weight_kg = safe_int(request.form.get("weight_kg"), default=60, minimum=35, maximum=250)
        last_donation_date = (request.form.get("last_donation_date") or "").strip()

        # Validation
        if not full_name or not email or not password or not phone or not city:
            flash("Please complete all required name, email, phone, city, and password fields.", "danger")
            return render_template("register.html", form_data=request.form)

        if role not in ROLES:
            flash("Invalid role selected.", "danger")
            return render_template("register.html", form_data=request.form)

        if len(password) < 6:
            flash("Password must be at least 6 characters long.", "danger")
            return render_template("register.html", form_data=request.form)

        if password != confirm_password:
            flash("Passwords do not match.", "danger")
            return render_template("register.html", form_data=request.form)

        if role == "admin" and not hmac.compare_digest(admin_code, CONFIG["ADMIN_INVITE_CODE"]):
            flash("Invalid Administrator Invite Code. Check ADMIN_INVITE_CODE configuration.", "danger")
            return render_template("register.html", form_data=request.form)

        if role == "donor" and not blood_group:
            flash("Please select a valid blood group for donor registration.", "danger")
            return render_template("register.html", form_data=request.form)

        if store.find_user_by_email(email):
            flash("An account with this email already exists. Please sign in.", "warning")
            return render_template("register.html", form_data=request.form)

        now = utc_now_iso()
        user_id = new_id("USR")
        user_item = {
            "user_id": user_id,
            "full_name": full_name,
            "email": email,
            "password_hash": generate_password_hash(password),
            "role": role,
            "phone": phone,
            "city": city,
            "hospital_name": hospital_name,
            "status": "active",
            "created_at": now,
            "updated_at": now,
        }
        store.put_item("users", user_item)

        if role == "donor":
            elig = compute_donor_eligibility(last_donation_date, age=age, weight_kg=weight_kg)
            donor_item = {
                "donor_id": new_id("DON"),
                "user_id": user_id,
                "full_name": full_name,
                "email": email,
                "phone": phone,
                "blood_group": blood_group,
                "age": age,
                "weight_kg": weight_kg,
                "city": city,
                "address": "",
                "availability_status": "available" if elig["eligible"] else "cooldown",
                "last_donation_date": last_donation_date,
                "total_donations": 0,
                "medical_eligible": elig["eligible"],
                "sns_subscribed": False,
                "notes": "Self-registered online.",
                "created_at": now,
                "updated_at": now,
            }
            store.put_item("donors", donor_item)

        session.clear()
        session["user_id"] = user_id
        session["user_role"] = role
        session["user_name"] = full_name
        session["_csrf_token"] = secrets.token_hex(24)
        session.permanent = True

        flash(f"Account created! Welcome to BloodBridge as {role.capitalize()}.", "success")
        return redirect(url_for("dashboard"))

    return render_template("register.html", form_data={})


@app.route("/logout", methods=["POST"])
@login_required
def logout():
    """Terminate the current authenticated session."""
    session.clear()
    flash("You have been signed out securely.", "info")
    return redirect(url_for("index"))


# ---------------------------------------------------------------------------
# Role Dashboards
# ---------------------------------------------------------------------------


@app.route("/dashboard")
@login_required
def dashboard():
    """Redirect authenticated users to their role-specific workspace."""
    user = current_user()
    role = user.get("role") if user else ""
    if role == "admin":
        return redirect(url_for("admin_dashboard"))
    if role == "donor":
        return redirect(url_for("donor_dashboard"))
    return redirect(url_for("recipient_dashboard"))


@app.route("/admin/dashboard")
@roles_required("admin")
def admin_dashboard():
    """Administrator overview: KPIs, critical requests, low-stock warnings, and quick actions."""
    inv_items = store.scan_all("inventory")
    inv_summary = aggregate_inventory(inv_items)
    donors = store.scan_all("donors")
    requests_list = store.scan_all("requests")
    donations = store.scan_all("donations")
    notifications = store.scan_all("notifications")

    # Sort requests: pending/approved critical first, then newest
    urgency_rank = {"critical": 0, "urgent": 1, "normal": 2}
    status_rank = {"pending": 0, "approved": 1, "fulfilled": 2, "rejected": 3, "cancelled": 4}
    requests_list.sort(
        key=lambda r: (
            status_rank.get(r.get("status", "pending"), 9),
            urgency_rank.get(r.get("urgency", "normal"), 9),
            r.get("created_at", ""),
        )
    )
    notifications.sort(key=lambda n: n.get("created_at", ""), reverse=True)

    kpis = {
        "total_units": inv_summary["total_units"],
        "total_donors": len(donors),
        "available_donors": sum(1 for d in donors if d.get("availability_status") == "available"),
        "pending_requests": sum(1 for r in requests_list if r.get("status") in ("pending", "approved")),
        "critical_requests": sum(
            1
            for r in requests_list
            if r.get("status") in ("pending", "approved") and r.get("urgency") == "critical"
        ),
        "fulfilled_requests": sum(1 for r in requests_list if r.get("status") == "fulfilled"),
        "low_stock_count": len(inv_summary["low_stock_groups"]),
        "total_donations": len([d for d in donations if d.get("status") == "completed"]),
    }

    return render_template(
        "admin_dashboard.html",
        kpis=kpis,
        inv_summary=inv_summary,
        recent_requests=requests_list[:8],
        recent_notifications=notifications[:5],
    )


@app.route("/donor/dashboard", methods=["GET", "POST"])
@roles_required("donor")
def donor_dashboard():
    """Donor workspace: profile, 56-day cooldown check, availability toggle, matching requests."""
    user = current_user()
    assert user is not None
    donor = store.find_donor_by_user_id(user["user_id"])

    # Auto-create donor record if missing for any reason
    if not donor:
        now = utc_now_iso()
        donor = store.put_item(
            "donors",
            {
                "donor_id": new_id("DON"),
                "user_id": user["user_id"],
                "full_name": user["full_name"],
                "email": user["email"],
                "phone": user.get("phone", ""),
                "blood_group": "O+",
                "age": 25,
                "weight_kg": 65,
                "city": user.get("city", ""),
                "address": "",
                "availability_status": "available",
                "last_donation_date": "",
                "total_donations": 0,
                "medical_eligible": True,
                "sns_subscribed": False,
                "notes": "",
                "created_at": now,
                "updated_at": now,
            },
        )

    if request.method == "POST":
        action = request.form.get("action", "update_profile")
        now = utc_now_iso()

        if action == "toggle_availability":
            new_status = (request.form.get("availability_status") or "").strip().lower()
            if new_status not in ("available", "unavailable"):
                flash("Invalid availability status.", "danger")
                return redirect(url_for("donor_dashboard"))

            elig = compute_donor_eligibility(
                donor.get("last_donation_date"),
                age=safe_int(donor.get("age"), 25),
                weight_kg=safe_int(donor.get("weight_kg"), 65),
            )
            if new_status == "available" and not elig["eligible"]:
                flash("Cannot set status to Available: " + " ".join(elig["reasons"]), "warning")
                return redirect(url_for("donor_dashboard"))

            store.update_fields(
                "donors",
                donor["donor_id"],
                {"availability_status": new_status, "updated_at": now},
            )
            flash(f"Your donor availability is now '{new_status.upper()}'.", "success")
            return redirect(url_for("donor_dashboard"))

        # Profile update
        phone = (request.form.get("phone") or donor.get("phone", "")).strip()
        city = (request.form.get("city") or donor.get("city", "")).strip()
        address = (request.form.get("address") or "").strip()
        blood_group = normalize_blood_group(request.form.get("blood_group")) or donor.get("blood_group", "O+")
        age = safe_int(request.form.get("age"), default=safe_int(donor.get("age"), 25), minimum=18, maximum=65)
        weight_kg = safe_int(
            request.form.get("weight_kg"),
            default=safe_int(donor.get("weight_kg"), 60),
            minimum=35,
            maximum=250,
        )
        last_donation_date = (request.form.get("last_donation_date") or "").strip()

        elig = compute_donor_eligibility(last_donation_date, age=age, weight_kg=weight_kg)
        avail_status = donor.get("availability_status", "available")
        if not elig["eligible"]:
            avail_status = "cooldown"
        elif avail_status == "cooldown":
            avail_status = "available"

        store.update_fields(
            "donors",
            donor["donor_id"],
            {
                "phone": phone,
                "city": city,
                "address": address,
                "blood_group": blood_group,
                "age": age,
                "weight_kg": weight_kg,
                "last_donation_date": last_donation_date,
                "medical_eligible": elig["eligible"],
                "availability_status": avail_status,
                "updated_at": now,
            },
        )
        store.update_fields("users", user["user_id"], {"phone": phone, "city": city, "updated_at": now})
        flash("Donor profile and eligibility updated.", "success")
        return redirect(url_for("donor_dashboard"))

    eligibility = compute_donor_eligibility(
        donor.get("last_donation_date"),
        age=safe_int(donor.get("age"), 25),
        weight_kg=safe_int(donor.get("weight_kg"), 65),
    )
    can_donate_to = DONOR_COMPATIBLE_RECIPIENTS.get(donor.get("blood_group", ""), ())

    all_requests = store.scan_all("requests")
    matching_requests = [
        req
        for req in all_requests
        if req.get("status") in ("pending", "approved") and req.get("blood_group") in can_donate_to
    ]
    matching_requests.sort(
        key=lambda r: (
            0 if r.get("urgency") == "critical" else (1 if r.get("urgency") == "urgent" else 2),
            r.get("created_at", ""),
        )
    )

    my_donations = [
        d for d in store.scan_all("donations") if d.get("donor_id") == donor["donor_id"]
    ]
    my_donations.sort(key=lambda d: d.get("created_at", ""), reverse=True)
    pledged_request_ids = {d.get("linked_request_id") for d in my_donations if d.get("linked_request_id")}

    return render_template(
        "donor_dashboard.html",
        donor=donor,
        eligibility=eligibility,
        can_donate_to=can_donate_to,
        matching_requests=matching_requests,
        my_donations=my_donations,
        pledged_request_ids=pledged_request_ids,
    )


@app.route("/recipient/dashboard", methods=["GET", "POST"])
@roles_required("recipient")
def recipient_dashboard():
    """Recipient & Hospital workspace: submit emergency requests, inspect stock, track status."""
    user = current_user()
    assert user is not None

    if request.method == "POST":
        return _handle_create_request(user, redirect_endpoint="recipient_dashboard")

    inv_summary = aggregate_inventory(store.scan_all("inventory"))
    all_requests = store.scan_all("requests")
    my_requests = [
        req for req in all_requests if req.get("recipient_user_id") == user["user_id"]
    ]
    my_requests.sort(key=lambda r: r.get("created_at", ""), reverse=True)

    return render_template(
        "recipient_dashboard.html",
        inv_summary=inv_summary,
        my_requests=my_requests,
    )


# ---------------------------------------------------------------------------
# Inventory Management Routes
# ---------------------------------------------------------------------------


@app.route("/inventory", methods=["GET", "POST"])
@login_required
def inventory():
    """View blood inventory across groups; Admins can add new stock batches."""
    user = current_user()
    assert user is not None

    if request.method == "POST":
        if user.get("role") != "admin":
            flash("Only administrators can modify blood inventory.", "danger")
            return redirect(url_for("inventory"))

        blood_group = normalize_blood_group(request.form.get("blood_group"))
        component_type = (request.form.get("component_type") or "Whole Blood").strip()
        blood_bank_name = (request.form.get("blood_bank_name") or "Central BloodBridge Bank").strip()
        city = (request.form.get("city") or "Metro Central").strip()
        units_available = safe_int(request.form.get("units_available"), default=0, minimum=0, maximum=10000)
        min_threshold = safe_int(request.form.get("min_threshold"), default=5, minimum=0, maximum=1000)
        expiry_date = (request.form.get("expiry_date") or (date.today() + timedelta(days=35)).isoformat()).strip()

        if not blood_group:
            flash("Please choose a valid blood group.", "danger")
            return redirect(url_for("inventory"))
        if component_type not in COMPONENT_TYPES:
            component_type = "Whole Blood"

        now = utc_now_iso()
        batch = {
            "inventory_id": new_id("INV"),
            "blood_group": blood_group,
            "component_type": component_type,
            "blood_bank_name": blood_bank_name,
            "city": city,
            "units_available": units_available,
            "min_threshold": min_threshold,
            "expiry_date": expiry_date,
            "updated_by": user["full_name"],
            "created_at": now,
            "updated_at": now,
        }
        store.put_item("inventory", batch)
        check_and_alert_low_stock(blood_group, triggered_by=user["full_name"])
        flash(f"Added {units_available} units of {blood_group} ({component_type}).", "success")
        return redirect(url_for("inventory"))

    all_items = store.scan_all("inventory")
    inv_summary = aggregate_inventory(all_items)
    for item in all_items:
        item["is_expired"] = is_expired_date(item.get("expiry_date"))
        units = safe_int(item.get("units_available"), 0, minimum=0)
        thresh = safe_int(item.get("min_threshold"), 5, minimum=0)
        if item["is_expired"]:
            item["stock_state"] = "expired"
        elif units <= 0:
            item["stock_state"] = "out_of_stock"
        elif units <= thresh:
            item["stock_state"] = "low_stock"
        else:
            item["stock_state"] = "adequate"

    all_items.sort(key=lambda i: (BLOOD_GROUPS.index(i["blood_group"]) if i.get("blood_group") in BLOOD_GROUPS else 99, i.get("expiry_date", "")))

    return render_template(
        "inventory.html",
        items=all_items,
        inv_summary=inv_summary,
    )


@app.route("/inventory/<inventory_id>/adjust", methods=["POST"])
@roles_required("admin")
def adjust_inventory(inventory_id: str):
    """Adjust unit count or threshold on a specific inventory batch."""
    user = current_user()
    assert user is not None
    batch = store.get_item("inventory", inventory_id)
    if not batch:
        flash("Inventory record not found.", "danger")
        return redirect(url_for("inventory"))

    mode = request.form.get("mode", "delta")
    current_units = safe_int(batch.get("units_available"), 0, minimum=0)
    new_threshold = safe_int(
        request.form.get("min_threshold"),
        default=safe_int(batch.get("min_threshold"), 5),
        minimum=0,
        maximum=1000,
    )

    if mode == "delta":
        delta = safe_int(request.form.get("delta"), default=0, minimum=-1000, maximum=1000)
        new_units = max(0, current_units + delta)
    else:
        new_units = safe_int(request.form.get("units_available"), default=current_units, minimum=0, maximum=10000)

    store.update_fields(
        "inventory",
        inventory_id,
        {
            "units_available": new_units,
            "min_threshold": new_threshold,
            "updated_by": user["full_name"],
            "updated_at": utc_now_iso(),
        },
    )
    check_and_alert_low_stock(batch["blood_group"], triggered_by=user["full_name"])
    flash(f"Updated {batch['blood_group']} stock at {batch.get('blood_bank_name', 'Bank')} to {new_units} units.", "success")
    return redirect(url_for("inventory"))


@app.route("/inventory/<inventory_id>/delete", methods=["POST"])
@roles_required("admin")
def delete_inventory(inventory_id: str):
    """Delete an obsolete or expired inventory batch."""
    batch = store.get_item("inventory", inventory_id)
    if not batch:
        flash("Inventory record not found.", "warning")
    else:
        store.delete_item("inventory", inventory_id)
        flash(f"Removed inventory batch {inventory_id} ({batch.get('blood_group', '')}).", "info")
    return redirect(url_for("inventory"))


# ---------------------------------------------------------------------------
# Donor Registry & Donation Verification (Admin)
# ---------------------------------------------------------------------------


@app.route("/donors", methods=["GET", "POST"])
@roles_required("admin")
def donors():
    """Admin donor registry: search donors, register walk-in donors, and verify donations."""
    user = current_user()
    assert user is not None

    if request.method == "POST":
        full_name = (request.form.get("full_name") or "").strip()
        email = (request.form.get("email") or "").strip().lower()
        phone = (request.form.get("phone") or "").strip()
        blood_group = normalize_blood_group(request.form.get("blood_group"))
        age = safe_int(request.form.get("age"), default=26, minimum=18, maximum=65)
        weight_kg = safe_int(request.form.get("weight_kg"), default=65, minimum=35, maximum=250)
        city = (request.form.get("city") or "").strip()
        address = (request.form.get("address") or "").strip()
        last_donation_date = (request.form.get("last_donation_date") or "").strip()
        notes = (request.form.get("notes") or "").strip()

        if not full_name or not phone or not blood_group or not city:
            flash("Full name, phone, blood group, and city are required.", "danger")
            return redirect(url_for("donors"))

        elig = compute_donor_eligibility(last_donation_date, age=age, weight_kg=weight_kg)
        now = utc_now_iso()
        donor_item = {
            "donor_id": new_id("DON"),
            "user_id": "",
            "full_name": full_name,
            "email": email,
            "phone": phone,
            "blood_group": blood_group,
            "age": age,
            "weight_kg": weight_kg,
            "city": city,
            "address": address,
            "availability_status": "available" if elig["eligible"] else "cooldown",
            "last_donation_date": last_donation_date,
            "total_donations": 0,
            "medical_eligible": elig["eligible"],
            "sns_subscribed": False,
            "notes": notes or "Walk-in donor registered by administrator.",
            "created_at": now,
            "updated_at": now,
        }
        store.put_item("donors", donor_item)
        flash(f"Registered donor {full_name} ({blood_group}).", "success")
        return redirect(url_for("donors"))

    all_donors = store.scan_all("donors")
    for d in all_donors:
        d["eligibility"] = compute_donor_eligibility(
            d.get("last_donation_date"),
            age=safe_int(d.get("age"), 25),
            weight_kg=safe_int(d.get("weight_kg"), 65),
        )
    all_donors.sort(
        key=lambda d: (0 if d.get("availability_status") == "available" else 1, d.get("full_name", "").lower())
    )

    donations = store.scan_all("donations")
    donations.sort(key=lambda x: x.get("created_at", ""), reverse=True)

    return render_template(
        "donors.html",
        donors=all_donors,
        recent_donations=donations[:10],
    )


@app.route("/donors/<donor_id>/toggle-availability", methods=["POST"])
@roles_required("admin")
def admin_toggle_donor_availability(donor_id: str):
    """Toggle a donor's availability status from the Admin Donor Registry."""
    donor = store.get_item("donors", donor_id)
    if not donor:
        flash("Donor record not found.", "danger")
        return redirect(url_for("donors"))

    current_status = donor.get("availability_status", "available")
    target_status = "unavailable" if current_status == "available" else "available"
    if target_status == "available":
        elig = compute_donor_eligibility(
            donor.get("last_donation_date"),
            age=safe_int(donor.get("age"), 25),
            weight_kg=safe_int(donor.get("weight_kg"), 65),
        )
        if not elig["eligible"]:
            flash(f"Cannot mark {donor['full_name']} available: {' '.join(elig['reasons'])}", "warning")
            return redirect(url_for("donors"))

    store.update_fields(
        "donors",
        donor_id,
        {"availability_status": target_status, "updated_at": utc_now_iso()},
    )
    flash(f"Updated {donor['full_name']} availability to '{target_status}'.", "success")
    return redirect(url_for("donors"))


@app.route("/donors/<donor_id>/record-donation", methods=["POST"])
@roles_required("admin")
def record_verified_donation(donor_id: str):
    """
    Record a verified donation:
    - Inserts record into BloodBridge_Donations
    - Updates donor total_donations, last_donation_date, and cooldown status
    - Adds donated units into BloodBridge_Inventory
    """
    user = current_user()
    assert user is not None
    donor = store.get_item("donors", donor_id)
    if not donor:
        flash("Donor record not found.", "danger")
        return redirect(url_for("donors"))

    units = safe_int(request.form.get("units_donated"), default=1, minimum=1, maximum=4)
    donation_date = (request.form.get("donation_date") or today_iso()).strip()
    blood_bank_name = (request.form.get("blood_bank_name") or "Central BloodBridge Bank").strip()
    notes = (request.form.get("notes") or "Verified by blood bank administrator.").strip()

    now = utc_now_iso()
    donation_item = {
        "donation_id": new_id("DONLOG"),
        "donor_id": donor_id,
        "donor_name": donor["full_name"],
        "blood_group": donor["blood_group"],
        "units_donated": units,
        "donation_type": "voluntary",
        "linked_request_id": "",
        "blood_bank_name": blood_bank_name,
        "city": donor.get("city", "Metro Central"),
        "donation_date": donation_date,
        "status": "completed",
        "verified_by": user["full_name"],
        "notes": notes,
        "created_at": now,
        "updated_at": now,
    }
    store.put_item("donations", donation_item)

    new_count = safe_int(donor.get("total_donations"), 0, minimum=0) + 1
    store.update_fields(
        "donors",
        donor_id,
        {
            "total_donations": new_count,
            "last_donation_date": donation_date,
            "availability_status": "cooldown",
            "medical_eligible": False,
            "updated_at": now,
        },
    )

    add_units_from_donation(
        blood_group=donor["blood_group"],
        units=units,
        blood_bank_name=blood_bank_name,
        city=donor.get("city", "Metro Central"),
        verified_by=user["full_name"],
    )

    flash(
        f"Verified {units} unit(s) of {donor['blood_group']} from {donor['full_name']}. Inventory updated!",
        "success",
    )
    return redirect(url_for("donors"))


# ---------------------------------------------------------------------------
# Emergency Blood Requests & Fulfillment Routes
# ---------------------------------------------------------------------------


def _handle_create_request(user: dict[str, Any], redirect_endpoint: str):
    """Shared handler to validate and persist a new blood request and emit SNS alerts for urgent cases."""
    patient_name = (request.form.get("patient_name") or "").strip()
    hospital_name = (request.form.get("hospital_name") or user.get("hospital_name") or "").strip()
    city = (request.form.get("city") or user.get("city") or "").strip()
    contact_phone = (request.form.get("contact_phone") or user.get("phone") or "").strip()
    blood_group = normalize_blood_group(request.form.get("blood_group"))
    component_type = (request.form.get("component_type") or "Whole Blood").strip()
    units_requested = safe_int(request.form.get("units_requested"), default=1, minimum=1, maximum=25)
    urgency = (request.form.get("urgency") or "urgent").strip().lower()
    medical_reason = (request.form.get("medical_reason") or "").strip()

    if not patient_name or not hospital_name or not city or not contact_phone or not blood_group:
        flash("Please provide patient name, hospital, city, contact phone, and valid blood group.", "danger")
        return redirect(url_for(redirect_endpoint))

    if component_type not in COMPONENT_TYPES:
        component_type = "Whole Blood"
    if urgency not in URGENCY_LEVELS:
        urgency = "urgent"

    now = utc_now_iso()
    request_id = new_id("REQ")
    sns_sent = False
    sns_msg_id = ""

    if urgency in ("critical", "urgent"):
        notif = publish_sns_alert(
            subject=f"[{urgency.upper()}] BloodBridge: {units_requested}u {blood_group} needed at {hospital_name}",
            message=(
                f"Urgency: {urgency.upper()}\n"
                f"Request ID: {request_id}\n"
                f"Blood Group: {blood_group} ({component_type})\n"
                f"Units Required: {units_requested}\n"
                f"Hospital / Location: {hospital_name}, {city}\n"
                f"Contact: {user['full_name']} ({contact_phone})\n"
                f"Reason: {medical_reason or 'Urgent clinical requirement'}"
            ),
            event_type="emergency_request",
            target_blood_group=blood_group,
            related_request_id=request_id,
            triggered_by=user["full_name"],
        )
        sns_sent = notif["delivery_status"] in ("sent_via_sns", "local_simulated")
        sns_msg_id = notif.get("sns_message_id", "")

    req_item = {
        "request_id": request_id,
        "recipient_user_id": user["user_id"],
        "requester_name": user["full_name"],
        "patient_name": patient_name,
        "contact_phone": contact_phone,
        "contact_email": user["email"],
        "hospital_name": hospital_name,
        "city": city,
        "blood_group": blood_group,
        "component_type": component_type,
        "units_requested": units_requested,
        "units_fulfilled": 0,
        "urgency": urgency,
        "status": "pending",
        "medical_reason": medical_reason,
        "assigned_donor_id": "",
        "assigned_donor_name": "",
        "admin_notes": "",
        "sns_alert_sent": sns_sent,
        "sns_message_id": sns_msg_id,
        "created_at": now,
        "updated_at": now,
    }
    store.put_item("requests", req_item)

    if urgency in ("critical", "urgent"):
        flash(
            f"Emergency request {request_id} submitted for {units_requested} unit(s) of {blood_group} and alert dispatched!",
            "success",
        )
    else:
        flash(f"Blood request {request_id} submitted successfully.", "success")
    return redirect(url_for(redirect_endpoint))


@app.route("/requests", methods=["GET", "POST"])
@login_required
def requests_page():
    """Role-aware emergency requests hub: full coordination for Admins, own requests for Recipients, matching requests for Donors."""
    user = current_user()
    assert user is not None
    role = user.get("role")

    if request.method == "POST":
        if role not in ("admin", "recipient"):
            flash("Donors can pledge to existing requests rather than creating recipient requests.", "warning")
            return redirect(url_for("requests_page"))
        return _handle_create_request(user, redirect_endpoint="requests_page")

    all_requests = store.scan_all("requests")
    all_inventory = store.scan_all("inventory")
    all_donors = store.scan_all("donors")

    donor_profile = store.find_donor_by_user_id(user["user_id"]) if role == "donor" else None
    pledged_request_ids: set[str] = set()
    if donor_profile:
        pledged_request_ids = {
            d.get("linked_request_id")
            for d in store.scan_all("donations")
            if d.get("donor_id") == donor_profile["donor_id"] and d.get("linked_request_id")
        }

    if role == "recipient":
        visible_requests = [r for r in all_requests if r.get("recipient_user_id") == user["user_id"]]
    elif role == "donor" and donor_profile:
        compatible_targets = DONOR_COMPATIBLE_RECIPIENTS.get(donor_profile.get("blood_group", ""), ())
        visible_requests = [
            r
            for r in all_requests
            if r.get("status") in ("pending", "approved") and r.get("blood_group") in compatible_targets
        ]
    else:
        visible_requests = all_requests

    # Attach live compatible stock & available donor candidates for Admin decision making
    available_donors = [d for d in all_donors if d.get("availability_status") == "available"]
    for req in visible_requests:
        bg = req.get("blood_group", "")
        req["stock_match"] = get_compatible_stock_for_group(bg, all_inventory)
        compat_groups = RECIPIENT_COMPATIBLE_DONORS.get(bg, (bg,))
        req["matching_donors"] = [d for d in available_donors if d.get("blood_group") in compat_groups]

    urgency_rank = {"critical": 0, "urgent": 1, "normal": 2}
    status_rank = {"pending": 0, "approved": 1, "fulfilled": 2, "rejected": 3, "cancelled": 4}
    visible_requests.sort(
        key=lambda r: (
            status_rank.get(r.get("status", "pending"), 9),
            urgency_rank.get(r.get("urgency", "normal"), 9),
            r.get("created_at", ""),
        )
    )

    return render_template(
        "requests.html",
        requests_list=visible_requests,
        donor_profile=donor_profile,
        pledged_request_ids=pledged_request_ids,
    )


@app.route("/requests/<request_id>/action", methods=["POST"])
@login_required
def request_action(request_id: str):
    """Execute workflow transitions on a blood request (approve, fulfill, reject, cancel, assign_donor, sns_alert)."""
    user = current_user()
    assert user is not None
    role = user.get("role")
    req = store.get_item("requests", request_id)
    if not req:
        flash("Blood request not found.", "danger")
        return redirect(url_for("requests_page"))

    action = (request.form.get("action") or "").strip().lower()
    admin_notes = (request.form.get("admin_notes") or "").strip()
    now = utc_now_iso()

    if action == "cancel":
        is_owner = req.get("recipient_user_id") == user["user_id"]
        if role != "admin" and not is_owner:
            flash("You are not authorized to cancel this request.", "danger")
            return redirect(url_for("requests_page"))
        if req.get("status") not in ("pending", "approved"):
            flash("Only pending or approved requests can be cancelled.", "warning")
            return redirect(url_for("requests_page"))
        store.update_fields(
            "requests",
            request_id,
            {"status": "cancelled", "admin_notes": admin_notes or "Cancelled by requester.", "updated_at": now},
        )
        flash(f"Request {request_id} cancelled.", "info")
        return redirect(url_for("recipient_dashboard" if role == "recipient" else "requests_page"))

    # All remaining request actions require Admin role
    if role != "admin":
        flash("Only administrators can manage request fulfillment.", "danger")
        return redirect(url_for("requests_page"))

    if action == "approve":
        if req.get("status") != "pending":
            flash("Only pending requests can be approved.", "warning")
            return redirect(url_for("requests_page"))
        store.update_fields(
            "requests",
            request_id,
            {"status": "approved", "admin_notes": admin_notes or "Approved by administrator.", "updated_at": now},
        )
        flash(f"Request {request_id} marked as Approved.", "success")

    elif action == "reject":
        if req.get("status") not in ("pending", "approved"):
            flash("Only active requests can be rejected.", "warning")
            return redirect(url_for("requests_page"))
        store.update_fields(
            "requests",
            request_id,
            {"status": "rejected", "admin_notes": admin_notes or "Rejected by administrator.", "updated_at": now},
        )
        publish_sns_alert(
            subject=f"BloodBridge Request Update: {request_id} Rejected",
            message=f"Request {request_id} ({req['blood_group']} at {req['hospital_name']}) was rejected. Notes: {admin_notes or 'None'}",
            event_type="request_status_update",
            target_blood_group=req["blood_group"],
            related_request_id=request_id,
            triggered_by=user["full_name"],
        )
        flash(f"Request {request_id} rejected.", "info")

    elif action == "fulfill":
        if req.get("status") not in ("pending", "approved"):
            flash("Request is already closed.", "warning")
            return redirect(url_for("requests_page"))

        allow_compatible = request.form.get("allow_compatible") == "1"
        units_needed = safe_int(req.get("units_requested"), 1, minimum=1)
        ok, msg, _ = deduct_blood_units(
            target_blood_group=req["blood_group"],
            units_needed=units_needed,
            allow_compatible=allow_compatible,
            updated_by=user["full_name"],
        )
        if not ok:
            flash(msg, "danger")
            return redirect(url_for("requests_page"))

        full_notes = f"{admin_notes + ' | ' if admin_notes else ''}{msg}"
        store.update_fields(
            "requests",
            request_id,
            {
                "status": "fulfilled",
                "units_fulfilled": units_needed,
                "admin_notes": full_notes,
                "updated_at": now,
            },
        )
        check_and_alert_low_stock(req["blood_group"], triggered_by=user["full_name"])
        publish_sns_alert(
            subject=f"BloodBridge Fulfilled: {request_id} ({units_needed}u {req['blood_group']})",
            message=(
                f"Request {request_id} for {req['patient_name']} at {req['hospital_name']} "
                f"has been FULFILLED. {msg}"
            ),
            event_type="request_fulfilled",
            target_blood_group=req["blood_group"],
            related_request_id=request_id,
            triggered_by=user["full_name"],
        )
        flash(f"Request {request_id} fulfilled! {msg}", "success")

    elif action == "assign_donor":
        donor_id = (request.form.get("donor_id") or "").strip()
        donor = store.get_item("donors", donor_id)
        if not donor:
            flash("Selected donor was not found.", "danger")
            return redirect(url_for("requests_page"))
        store.update_fields(
            "requests",
            request_id,
            {
                "assigned_donor_id": donor["donor_id"],
                "assigned_donor_name": donor["full_name"],
                "status": "approved" if req.get("status") == "pending" else req.get("status"),
                "admin_notes": admin_notes or f"Matched with donor {donor['full_name']} ({donor['blood_group']}).",
                "updated_at": now,
            },
        )
        publish_sns_alert(
            subject=f"Donor Assigned for {request_id}: {donor['full_name']} ({donor['blood_group']})",
            message=(
                f"Donor {donor['full_name']} ({donor['blood_group']}, {donor.get('phone', '')}) "
                f"has been matched to emergency request {request_id} at {req['hospital_name']}."
            ),
            event_type="donor_assigned",
            target_blood_group=req["blood_group"],
            related_request_id=request_id,
            triggered_by=user["full_name"],
        )
        flash(f"Assigned donor {donor['full_name']} to request {request_id}.", "success")

    elif action == "sns_alert":
        notif = publish_sns_alert(
            subject=f"[{req['urgency'].upper()}] Urgent Donor Call: {req['units_requested']}u {req['blood_group']} ({req['city']})",
            message=(
                f"BloodBridge Emergency Broadcast\n"
                f"Request ID: {request_id}\n"
                f"Hospital: {req['hospital_name']} ({req['city']})\n"
                f"Blood Group Needed: {req['blood_group']} ({req['units_requested']} units)\n"
                f"Contact Phone: {req['contact_phone']}\n"
                f"Note: {admin_notes or req.get('medical_reason', 'Immediate help needed.')}"
            ),
            event_type="manual_request_broadcast",
            target_blood_group=req["blood_group"],
            related_request_id=request_id,
            triggered_by=user["full_name"],
        )
        store.update_fields(
            "requests",
            request_id,
            {
                "sns_alert_sent": notif["delivery_status"] in ("sent_via_sns", "local_simulated"),
                "sns_message_id": notif.get("sns_message_id", ""),
                "updated_at": now,
            },
        )
        flash(f"SNS emergency broadcast logged ({notif['delivery_status']}).", "success")

    else:
        flash("Unknown action requested.", "warning")

    return redirect(url_for("requests_page"))


@app.route("/requests/<request_id>/pledge", methods=["POST"])
@roles_required("donor")
def pledge_to_request(request_id: str):
    """Allow an eligible donor to pledge response to a compatible emergency request."""
    user = current_user()
    assert user is not None
    donor = store.find_donor_by_user_id(user["user_id"])
    req = store.get_item("requests", request_id)
    if not donor or not req:
        flash("Donor profile or request not found.", "danger")
        return redirect(url_for("donor_dashboard"))

    if req.get("status") not in ("pending", "approved"):
        flash("This request is no longer active.", "warning")
        return redirect(url_for("donor_dashboard"))

    can_donate_to = DONOR_COMPATIBLE_RECIPIENTS.get(donor.get("blood_group", ""), ())
    if req.get("blood_group") not in can_donate_to:
        flash(
            f"Blood group mismatch: {donor['blood_group']} cannot safely donate to {req['blood_group']}.",
            "danger",
        )
        return redirect(url_for("donor_dashboard"))

    elig = compute_donor_eligibility(
        donor.get("last_donation_date"),
        age=safe_int(donor.get("age"), 25),
        weight_kg=safe_int(donor.get("weight_kg"), 65),
    )
    if not elig["eligible"]:
        flash("You are currently in a recovery/ineligible period: " + " ".join(elig["reasons"]), "warning")
        return redirect(url_for("donor_dashboard"))

    existing_pledges = [
        d
        for d in store.scan_all("donations")
        if d.get("donor_id") == donor["donor_id"] and d.get("linked_request_id") == request_id
    ]
    if existing_pledges:
        flash("You have already pledged for this emergency request.", "info")
        return redirect(url_for("donor_dashboard"))

    now = utc_now_iso()
    pledge = {
        "donation_id": new_id("DONLOG"),
        "donor_id": donor["donor_id"],
        "donor_name": donor["full_name"],
        "blood_group": donor["blood_group"],
        "units_donated": 1,
        "donation_type": "emergency_pledge",
        "linked_request_id": request_id,
        "blood_bank_name": req.get("hospital_name", ""),
        "city": req.get("city", ""),
        "donation_date": today_iso(),
        "status": "pledged",
        "verified_by": "",
        "notes": f"Donor pledged to respond to {req['hospital_name']}.",
        "created_at": now,
        "updated_at": now,
    }
    store.put_item("donations", pledge)

    publish_sns_alert(
        subject=f"Donor Pledge Received for {request_id}: {donor['full_name']} ({donor['blood_group']})",
        message=(
            f"Donor {donor['full_name']} ({donor['blood_group']}, {donor.get('phone', '')}) "
            f"pledged to donate for request {request_id} at {req['hospital_name']}."
        ),
        event_type="donor_pledge",
        target_blood_group=req["blood_group"],
        related_request_id=request_id,
        triggered_by=donor["full_name"],
    )
    flash(f"Thank you! Your pledge for {request_id} has been sent to coordinators.", "success")
    return redirect(url_for("donor_dashboard"))


# ---------------------------------------------------------------------------
# AWS Integration Diagnostics & SNS Broadcast Center (Admin)
# ---------------------------------------------------------------------------


@app.route("/admin/aws-status", methods=["GET", "POST"])
@roles_required("admin")
def aws_status():
    """Admin console for IAM identity verification, DynamoDB health, SNS publishing, and seeding."""
    user = current_user()
    assert user is not None

    if request.method == "POST":
        action = request.form.get("action", "")
        if action == "broadcast_sns":
            subject = (request.form.get("subject") or "BloodBridge Emergency Appeal").strip()
            message = (request.form.get("message") or "").strip()
            target_bg = normalize_blood_group(request.form.get("target_blood_group")) or "ALL"
            if not message:
                flash("Alert message cannot be empty.", "danger")
                return redirect(url_for("aws_status"))
            notif = publish_sns_alert(
                subject=subject,
                message=message,
                event_type="admin_broadcast",
                target_blood_group=target_bg,
                triggered_by=user["full_name"],
            )
            flash(f"Alert processed with status: {notif['delivery_status']}.", "success")
            return redirect(url_for("aws_status"))

        if action == "subscribe_sns":
            email = (request.form.get("email") or "").strip()
            if not email or "@" not in email:
                flash("Provide a valid email address for SNS subscription.", "danger")
                return redirect(url_for("aws_status"))
            ok, msg = subscribe_email_to_sns(email)
            flash(msg, "success" if ok else "warning")
            return redirect(url_for("aws_status"))

        if action == "seed_inventory":
            created = seed_default_inventory(store, updated_by=user["full_name"])
            if created:
                flash(f"Seeded {created} default blood group inventory records.", "success")
            else:
                flash("Inventory already contains records; seeding skipped.", "info")
            return redirect(url_for("aws_status"))

    notifications = store.scan_all("notifications")
    notifications.sort(key=lambda n: n.get("created_at", ""), reverse=True)

    return render_template(
        "aws_status.html",
        iam_identity=get_aws_identity(),
        tables_health=check_dynamodb_tables_health(),
        sns_status=get_sns_topic_status(),
        connection_note=store.connection_note,
        notifications=notifications[:25],
    )


# ---------------------------------------------------------------------------
# JSON API & EC2 Health Check Endpoints
# ---------------------------------------------------------------------------


@app.route("/api/inventory/summary")
def api_inventory_summary():
    """Return real-time aggregate blood units by blood group as JSON."""
    inv_summary = aggregate_inventory(store.scan_all("inventory"))
    return jsonify(
        {
            "total_units": inv_summary["total_units"],
            "low_stock_groups": inv_summary["low_stock_groups"],
            "groups": inv_summary["ordered"],
            "updated_at": utc_now_iso(),
        }
    )


@app.route("/health")
def health():
    """Health check endpoint for Amazon EC2 / Application Load Balancer target groups."""
    return jsonify(
        {
            "status": "healthy",
            "service": "BloodBridge",
            "storage_mode": store.mode,
            "aws_region": store.region,
            "sns_configured": bool(CONFIG["SNS_TOPIC_ARN"]),
            "timestamp": utc_now_iso(),
        }
    ), 200


if __name__ == "__main__":
    port = safe_int(os.environ.get("PORT"), default=5000, minimum=1, maximum=65535)
    debug = os.environ.get("FLASK_DEBUG", "false").strip().lower() == "true"
    app.run(host="0.0.0.0", port=port, debug=debug)
