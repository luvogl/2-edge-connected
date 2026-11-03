#!/usr/bin/env python3
"""Use a sibling harness checkout pinned by harness-version.txt."""
import os
from pathlib import Path
import subprocess
import sys


project = Path(__file__).resolve().parents[1]
harness = Path(os.environ.get("TCS_HARNESS_PATH", str(project.parent / "tcs-harness"))).expanduser().resolve()
runner = harness / "bin" / "tcs-harness"
if not runner.is_file():
    raise SystemExit("Clone tcs-harness next to this repository, or set TCS_HARNESS_PATH to its checkout.")
expected = (project / "harness-version.txt").read_text().strip()
actual = subprocess.run(["git", "-C", str(harness), "rev-parse", "HEAD"], capture_output=True, text=True)
if actual.returncode or actual.stdout.strip() != expected:
    raise SystemExit(f"Harness version mismatch. In the harness checkout, fetch and check out commit {expected}.")
dirty = subprocess.run(["git", "-C", str(harness), "diff", "--quiet", "HEAD"], capture_output=True)
if dirty.returncode:
    raise SystemExit("The pinned harness has uncommitted changes. Commit/review them and update the pin before research runs.")
os.execv(sys.executable, [sys.executable, str(runner), *sys.argv[1:], "--project", str(project)])
