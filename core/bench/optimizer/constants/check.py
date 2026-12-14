"""Compare optimized scalar control flow with the unoptimized Core machine."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE / "bench"))
from native.check import Case, compile_native, run, verify


def main():
    run(["lake", "build", "nativeC", "Vive.Model.Optimization.Constants"])
    run(["lake", "env", "lean", "--run", HERE / "Control.lean"])
    backend = CORE / ".lake/build/bin/nativeC"
    invalid = subprocess.run([backend, HERE / "ill-typed-arm.vive"], cwd=CORE, capture_output=True, text=True)
    assert invalid.returncode == 1 and "'x': expected owner, found word" in invalid.stderr, invalid.stderr
    alt = ("--branch-false",)
    control, failure, channel = (HERE / f"{name}.vive" for name in ("control", "failure", "channel"))
    cases = [
        Case(control, (), "ok", {0: 10, 3: 13}, {}),
        Case(control, alt, "ok", {0: 8, 3: 14}, {}),
        Case(failure, (), "ok", {1: 77, 3: 46}, {0: 1}),
        Case(failure, alt, "ok", {1: 77, 3: 52}, {0: 1}),
        Case(failure, ("--allocation-fails",), "err", {}, {}),
        Case(channel, (), "ok", {0: 7, 1: 15}, {}, libraries={
            "channel": {"sent": [7], "received": [7], "discarded": []}}),
        Case(channel, ("--channel-io-error",), "ok", {0: 7, 1: 88}, {}, libraries={
            "channel": {"sent": [], "received": [], "discarded": []}}),
    ]
    with tempfile.TemporaryDirectory(prefix="vive-constants-") as directory:
        for source in (control, failure, channel):
            exe = Path(directory) / source.stem
            compile_native(backend, os.environ.get("CC", "clang"), source, exe)
            for case in (c for c in cases if c.source == source):
                native = json.loads(run([exe, *case.args], timeout=10))
                reference = json.loads(run([backend, "reference", source, *case.args], timeout=10))
                verify(case, native, reference)
    print(f"{len(cases)} native runs matched the raw machine and independent words, receipts, and FIFO histories.")


if __name__ == "__main__":
    main()
