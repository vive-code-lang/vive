#!/usr/bin/env python3
"""Replay the saved eight-word histories through both C exports."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2] / "core"


def validate_observation(row):
    if not isinstance(row, dict) or row.keys() != {"inputs", "ok", "words", "fault"}:
        raise ValueError("expected an eight-word call and its result")
    if type(row["ok"]) is not bool or row["fault"] is not None:
        raise ValueError("invalid call status")
    for key, count in (("inputs", 8), ("words", int(row["ok"]))):
        values = row[key]
        if not isinstance(values, list) or len(values) != count:
            raise ValueError(f"expected {count} {key}")
        # Python equality alone accepts True and 1.0 for the integer 1.
        if any(type(n) is not int or not 0 <= n < 2**64 for n in values):
            raise ValueError(f"expected unsigned integers in {key}")
    return row


def observations(raw):
    def unique(pairs):
        fields = dict(pairs)
        if len(fields) != len(pairs):
            raise ValueError("duplicate observation field")
        return fields

    return [validate_observation(json.loads(line, object_pairs_hook=unique)) for line in raw.splitlines()]


def replay(directory):
    rows = json.loads((HERE / "cases.json").read_text())["cases"]
    inputs = [",".join(map(str, row["inputs"])) for row in rows]
    unit, binary = directory / "unit.c", directory / "observe"
    for entry in ("run", "control"):
        unit.write_bytes(subprocess.check_output([CORE / ".lake/build/bin/nativeC", "export",
                                                  HERE / "wire.vive", entry, "vive_result"]))
        subprocess.run([os.environ.get("CC", "cc"), "-O2", "-std=c11", "-I", CORE / "runtime",
                        "-include", HERE / "observer.h", unit, HERE / "observer.c", "-o", binary], check=True)
        results = observations(subprocess.check_output([binary, *inputs], text=True))
        for row, actual in zip(rows, results, strict=True):
            if actual != {"inputs": row["inputs"], **row["expected"]}:
                raise AssertionError((entry, row["id"], actual, row["expected"]))
        print(f"Matched {len(rows)} C calls to {entry}.")


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        replay(Path(tmp))
