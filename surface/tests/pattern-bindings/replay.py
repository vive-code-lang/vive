#!/usr/bin/env python3
"""Replay the saved eight-word histories through both C exports."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2] / "core"


def replay(directory):
    rows = json.loads((HERE / "cases.json").read_text())["cases"]
    inputs = [",".join(map(str, row["inputs"])) for row in rows]
    unit, binary = directory / "unit.c", directory / "observe"
    for entry in ("run", "control"):
        unit.write_bytes(subprocess.check_output([CORE / ".lake/build/bin/nativeC", "export",
                                                  HERE / "wire.vive", entry, "vive_result"]))
        subprocess.run([os.environ.get("CC", "cc"), "-O2", "-std=c11", "-I", CORE / "runtime",
                        "-include", HERE / "observer.h", unit, HERE / "observer.c", "-o", binary], check=True)
        results = subprocess.check_output([binary, *inputs], text=True).splitlines()
        for row, line in zip(rows, results, strict=True):
            actual = json.loads(line)
            if actual != {"inputs": row["inputs"], **row["expected"]}:
                raise AssertionError((entry, row["id"], actual, row["expected"]))
        print(f"Matched {len(rows)} C calls to {entry}.")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        replay(Path(tmp))
