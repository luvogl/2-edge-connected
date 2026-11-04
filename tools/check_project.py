"""Offline source-provenance and claim-index checks; no theorem certification."""
import hashlib
import json
from pathlib import Path
import re
import tomllib


def check(root: Path) -> None:
    provenance = json.loads((root / "notes/source-provenance.json").read_text())
    source = root / provenance["repository_path"]
    assert hashlib.sha256(source.read_bytes()).hexdigest() == provenance["sha256"], "Imported source changed"
    assert source.stat().st_size == provenance["bytes"], "Imported source size changed"
    text = source.read_text()
    labels = set(re.findall(r"\\label\{([^}]+)\}", text))
    index = json.loads((root / "notes/labels.json").read_text())
    assert set(index["labels"]) == labels, "Source label index is out of date"
    ledger = json.loads((root / "claims/ledger.json").read_text())
    ids = [claim["id"] for claim in ledger["claims"]]
    assert len(ids) == len(set(ids)), "Duplicate claim IDs"
    for claim in ledger["claims"]:
        reference = claim["source"]
        assert reference["path"] == provenance["repository_path"], "Unexpected source path"
        assert reference["label"] in labels, "Missing claim source label"
        assert "\\label{" + reference["label"] + "}" in text.splitlines()[reference["line"] - 1], "Stale claim source line"
        assert set(claim["depends_on"]) <= set(ids), "Unknown claim dependency"
    claims = {claim["id"]: claim for claim in ledger["claims"]}

    def walk(claim_id, ancestors):
        assert claim_id not in ancestors, "Cyclic claim dependencies"
        for dependency in claims[claim_id]["depends_on"]:
            walk(dependency, ancestors | {claim_id})

    for claim_id in claims:
        walk(claim_id, set())
    config = tomllib.loads((root / "harness.toml").read_text())
    paths = config["context_files"] + [worker["task"] for worker in config["workers"]]
    for name in paths:
        path = (root / name).resolve()
        assert path.is_relative_to(root.resolve()) and path.is_file(), f"Missing or external project input: {name}"
    assert type(config.get("automatic_handoff", False)) is bool, "automatic_handoff must be boolean"
    if config.get("handoff_file"):
        handoff_path = (root / config["handoff_file"]).resolve()
        assert handoff_path.is_relative_to(root.resolve()), "External handoff path"
        handoff = json.loads(handoff_path.read_text())
        assert handoff["review_status"] in {"human_review_pending", "human_reviewed"}
        assert re.fullmatch(r"[0-9a-f]{64}", handoff["bundle_sha256"]), "Missing evidence bundle hash"
        assert handoff["claims"] and handoff["next_steps"], "Handoff must preserve findings and open work"
        assert not Path(handoff["bundle"]).is_absolute(), "Bundle path must be portable"
        # The bulk local bundle is checked at launch, not required by GitHub CI.
    pin = (root / "harness-version.txt").read_text().strip()
    assert re.fullmatch(r"[0-9a-f]{40}", pin), "Harness must be pinned to a full Git commit"


if __name__ == "__main__":
    check(Path(__file__).resolve().parents[1])
    print("Source provenance, claim dependencies, task inputs, and harness pin are consistent. Mathematics remains unaudited.")
