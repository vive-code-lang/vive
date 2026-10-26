"""Check memory access decisions across a call and compare its native exits with Core."""

import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE / "bench"))
from native.check import Case, compile_native, run, verify


def histogram(steps):
    bins, cursor, digest = [0] * 16, 17, 0
    for _ in range(steps):
        cursor = (5 * cursor + 1) % 256
        bucket = cursor % len(bins)
        bins[bucket] += cursor + 1
        digest = (((digest * 33) ^ bins[bucket]) + cursor) % (1 << 64)
    return digest


def main():
    run(["lake", "build", "nativeC"])
    run(["lake", "env", "lean", "--run", HERE / "Analysis.lean"])
    backend = CORE / ".lake/build/bin/nativeC"
    walk, invalidate = HERE / "histogram.vive", HERE / "invalidation.vive"
    replace = HERE.parent / "differential/replace.vive"
    alternate = ("--branch-false",)
    cases = [
        Case(walk, (), "ok", {7: histogram(127)}, {0: 1, 4: 1}),
        Case(walk, ("--deny", "4", "0"), "err", {}, {0: 1}),
        Case(invalidate, (), "ok", {4: 1337}, {0: 1, 3: 1}),
        Case(invalidate, alternate, "ok", {4: 2313}, {0: 1, 3: 1}),
        Case(replace, alternate, "ok", {1: 19, 2: 23, 3: 2}, {0: 2}),
    ]
    with tempfile.TemporaryDirectory(prefix="vive-call-effects-") as tmp:
        for source in (walk, invalidate, replace):
            exe = Path(tmp) / source.stem
            compile_native(backend, os.environ.get("CC", "clang"), source, exe, "-O3")
            for case in (c for c in cases if c.source == source):
                result = json.loads(run([exe, *case.args], timeout=10))
                reference = json.loads(run([backend, "reference", source, *case.args], timeout=10))
                verify(case, result, reference)
            if source == walk:
                long = json.loads(run([exe, *alternate], timeout=10))
                assert long["status"] == "ok" and long["rows"][7]["word"] == histogram(1048573)
    print(f"{len(cases)} native/raw executions and the long histogram matched their independent results.")


if __name__ == "__main__":
    main()
