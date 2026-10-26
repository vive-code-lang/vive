"""Compare native saved-word forwarding with the raw interpreter and count runtime allocations."""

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
    run(["lake", "build", "nativeC"])
    backend = CORE / ".lake/build/bin/nativeC"
    cc = os.environ.get("CC", "clang")
    shared = HERE / "other-entry.vive"
    loop = HERE.parent / "scalars/call-loop.vive"
    digest = 0
    for index in range(1024):
        digest = (33 * digest + index) % 2**64
    checks = [
        (Case(loop, (), "ok", {2: digest}, {}), 0),
        (Case(shared, (), "ok", {0: 73, 1: 73, 2: 37, 3: 1}, {}), 1),
        (Case(shared, ("--branch-false",), "ok", {0: 37, 1: 99, 2: 0, 3: 2}, {}), 1),
    ]
    with tempfile.TemporaryDirectory(prefix="vive-saved-words-") as tmp:
        for source in (loop, shared):
            exe = Path(tmp) / source.stem
            compile_native(backend, cc, source, exe, HERE / "allocations.c",
                           "-Wl,--wrap=malloc", "-Wl,--wrap=free")
            for case, allocations in checks:
                if case.source != source:
                    continue
                native = subprocess.run([exe, *case.args], capture_output=True, text=True, check=True, timeout=10)
                reference = json.loads(run([backend, "reference", source, *case.args], timeout=10))
                verify(case, json.loads(native.stdout), reference)
                assert tuple(map(int, native.stderr.split())) == (allocations, allocations), (case, native.stderr)
    print("Three saved-word cases matched the raw machine, word results and allocation counts.")


if __name__ == "__main__":
    main()
