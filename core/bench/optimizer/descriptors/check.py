"""Compare descriptor reuse across a replacing call with the raw Core machine."""

import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE / "bench"))
from native.check import Case, compile_native, run, verify


def main():
    run(["lake", "build", "nativeC"])
    backend = CORE / ".lake/build/bin/nativeC"
    source = HERE / "replace.vive"
    cases = [
        Case(source, (), "ok", {2: 42}, {0: 2, 1: 1}),
        Case(source, ("--branch-false",), "ok", {2: 0}, {0: 1, 1: 1}),
        Case(source, ("--deny", "0", "1"), "err", {}, {0: 1, 1: 1}),
    ]
    with tempfile.TemporaryDirectory(prefix="vive-descriptors-") as tmp:
        exe = Path(tmp) / "replace"
        compile_native(backend, os.environ.get("CC", "clang"), source, exe)
        for case in cases:
            native = json.loads(run([exe, *case.args]))
            reference = json.loads(run([backend, "reference", source, *case.args]))
            verify(case, native, reference)
    print("Replacement, zero-length owner and allocation refusal matched on all words and receipts.")


if __name__ == "__main__":
    main()
