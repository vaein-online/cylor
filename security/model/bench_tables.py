"""Portable helpers shared by benchmark reports and the profile calculator."""

from pathlib import Path

SECURITY = Path(__file__).resolve().parent.parent
DATA = SECURITY / "bench"
SUMMARY = DATA / "summary.json"


def check_service_batches(original, extra):
    """Keep the two builds distinct but require comparable deployments."""
    a, b = original["machine"], extra["machine"]
    fields = (a.keys() | b.keys()) - {"commit", "binary_sha256"}
    changed = sorted(k for k in fields if k not in a or k not in b or a[k] != b[k])
    if changed:
        raise SystemExit("incompatible PostgreSQL benchmark batches: " + ", ".join(changed))


def num(x):
    if x is None:
        return "-"
    return f"{x:,.0f}" if abs(x) >= 100 else f"{x:.1f}" if abs(x) >= 10 else f"{x:.2f}"


def table(columns, rows):
    return "\n".join(["| " + " | ".join(columns) + " |", "|" + "|".join(" --- " for _ in columns) + "|",
                      *("| " + " | ".join(map(str, row)) + " |" for row in rows)])
