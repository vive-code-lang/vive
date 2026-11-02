"""Collect the original first-duplicate marks on independently filled vectors."""
from functools import cache
import gzip
import json
from pathlib import Path
import subprocess
import tempfile

from early import ENV, gold, read_callgrind

HERE = Path(__file__).resolve().parent


@cache
def original():
    return json.loads(gzip.decompress((HERE / "results/fresh-root-original.json.gz").read_bytes()))


def measure(args, programs):
    rows = original()["profiles"]
    if not args.full:
        cases = {("words", 0, "clock-first"), ("owners", 1, "kernel-first")}
        rows = [r for r in rows if (r["kind"], r["mode"], r["layout"]) in cases]
    observations = []
    with tempfile.TemporaryDirectory(prefix="vive-fresh-root-ir-") as tmp:
        root = args.profile_dir or Path(tmp)
        root.mkdir(parents=True, exist_ok=True)
        for row in rows:
            key = "/".join(row[k] for k in ("kind", "role", "layout"))
            profile = root / row["original_profile"]
            profile.parent.mkdir(parents=True, exist_ok=True)
            argv = [str(programs[key]), str(row["n"]), str(row["mode"]), "1"]
            output = subprocess.check_output([
                "valgrind", "--tool=callgrind", "--quiet", "--collect-atstart=no",
                "--toggle-collect=" + row["marker"], "--callgrind-out-file=" + str(profile), *argv,
            ], env=ENV, text=True)
            digest, elapsed = map(int, output.split())
            expected = gold("first-duplicate", row["kind"], (row["n"], row["mode"]))
            if digest != expected or digest != row["digest"] or elapsed <= 0:
                raise ValueError((key, argv[1:], digest, expected))
            pid, ir, _ = read_callgrind(profile)
            observations.append({"program": key, "argv": argv, "marker": row["marker"],
                                 "pid": pid, "digest": digest, "ir": ir, "original_ir": row["ir"]})
    return {"physical_profiles": len(observations),
            "matching_original_profiles": sum(r["ir"] == r["original_ir"] for r in observations),
            "observations": observations}
