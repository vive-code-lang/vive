"""Materialize historical checked clients in their own Python import environment."""
from pathlib import Path
import subprocess
import sys


def materialize(root, directory, study, kind):
    target = directory.resolve() / "client"
    subprocess.run([sys.executable, "-I", "-S", __file__, root, target, study, kind], check=True)
    return target / "workload.vive"


if __name__ == "__main__":
    root, target = map(Path, sys.argv[1:3])
    study, kind = sys.argv[3:]
    core = root / "core"
    sys.path[:0] = [str(core / "bench" / study), str(core)]
    if study in ("hash-storage", "clear-region"):
        sys.path.insert(0, str(core / "bench/hash-storage"))
        from measure import prepare
        clock = core / "bench/hash-storage/region/clock.vive" if study == "clear-region" else None
        prepare(target, kind, clock=clock)
    elif study == "hash-resize":
        from measure import source
        target.mkdir()
        source(target, kind)
    elif study == "hash-drain":
        from subject import trace
        target.mkdir()
        family, item = kind.split("_")
        trace(target, family, item == "owner", program="lifecycle").rename(target / "workload.vive")
    elif study == "map-filter":
        from client import trace
        target.mkdir()
        trace(target, kind, cost=True).rename(target / "workload.vive")
    elif study == "map-mut":
        from client import fixture
        target.mkdir()
        fixture(target, kind).rename(target / "workload.vive")
    elif study == "hash-filter":
        import os
        target.mkdir()
        template = (core / "bench/hash-filter/cost.vive.in").read_text()
        words = {"BORROW": "ref.word id resident", "READ": "set id key", "MAKE": "set key i", "TAG": "set tag key"}
        owners = {"BORROW": "ref.load id resident 0 else bad_read", "READ": "owner.load id key 0 else bad_key",
                  "MAKE": "xor tail i 90\n  owner.from key i tail else discard", "TAG": "owner.load tag key 0 else bad_key"}
        values = dict(words if kind == "word" else owners, T=kind,
                      MODULE=os.path.relpath(core / "std/owned_hash_set.vive", target))
        for key, value in values.items():
            template = template.replace(f"@{key}@", value)
        (target / "workload.vive").write_text(template)
