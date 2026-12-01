"""Replay the archived numeric evidence with the Python standard library."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PAIRS = (
    ("exact_check.py", "exact_results.json"),
    ("shell_check.py", "shell_results.json"),
    ("witness_check.py", "witness_results.json"),
    ("witness_interval.py", "witness_interval_results.json"),
    ("review_witness.py", "review_witness.json"),
    ("fixed_tv_control.py", "fixed_tv_control.json"),
)


def main():
    files = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        expected, name = line.split("  ", 1)
        if name in files or not (ROOT / name).is_file():
            raise SystemExit(f"Invalid manifest entry: {name}")
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != expected:
            raise SystemExit(f"SHA-256 mismatch: {name}")
        files[name] = expected
    print(f"PASS SHA-256 for {len(files)} package files", flush=True)
    if sys.version_info < (3, 9) or not __debug__:
        raise SystemExit("Python 3.9+ with assertions enabled is required.")
    for checker, expected in PAIRS:
        job = subprocess.run(
            [sys.executable, "-E", "-s", "-B", str(ROOT / "checks" / checker)],
            cwd=ROOT / "checks", capture_output=True, text=True, check=False,
        )
        if job.returncode != 0:
            raise SystemExit(f"{checker} exited {job.returncode}: {job.stderr}")
        if json.loads(job.stdout) != json.loads((ROOT / "checks" / expected).read_text()):
            raise SystemExit(f"JSON mismatch: {checker}")
        print(f"PASS {checker} agrees with {expected}", flush=True)


if __name__ == "__main__":
    main()
