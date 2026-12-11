"""Check native bounds optimizations against Core execution and independent outcomes."""

import json
import os
import re
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE / "bench"))
from native.check import Case, compile_native, run, verify


def check_programs(backend, compiler, work):
    loop = HERE / "loop.vive"
    literal = HERE / "literal.vive"
    join = HERE / "join.vive"
    invalidate = HERE / "invalidate.vive"
    extent = HERE / "extent.vive"
    stale = HERE / "stale.vive"
    cases = [
        Case(loop, (), "ok", {3: 35}, {0: 1}),
        Case(loop, ("--branch-false",), "ok", {3: 45}, {0: 1}),
        Case(literal, (), "ok", {1: 48}, {0: 1}),
        Case(literal, ("--allocation-fails",), "err", {}, {}),
        Case(join, (), "ok", {2: 14}, {0: 1}),
        Case(join, ("--branch-false",), "ok", {2: 22}, {0: 1}),
        Case(invalidate, (), "ok", {3: 4}, {0: 3}),
        Case(invalidate, ("--deny", "0", "1"), "err", {}, {0: 1}),
        Case(invalidate, ("--deny", "0", "2"), "err", {}, {0: 2}),
        Case(extent, (), "ok", {3: 45}, {0: 1}),
        Case(extent, ("--branch-false",), "ok", {3: 27}, {0: 1}),
        Case(extent, ("--deny", "0", "1"), "ok", {3: 19}, {0: 1}),
        Case(extent, ("--allocation-fails",), "err", {}, {}),
        Case(stale, (), "ok", {3: 17}, {0: 1}),
        Case(stale, ("--branch-false",), "ok", {3: 15}, {0: 1}),
    ]
    guards = {}
    for case in cases:
        source = case.source
        exe = work / source.stem
        if source not in guards:
            compile_native(backend, compiler, source, exe)
            # Indexed word accesses branch on the owner descriptor's length.
            code = exe.with_suffix(".c").read_text()
            guards[source] = len(re.findall(r"\bif \([^;\n]*\.len\b[^;\n]*\) goto ", code))
        native = json.loads(run([exe, *case.args], timeout=10))
        reference = json.loads(run([backend, "reference", source, *case.args], timeout=10))
        verify(case, native, reference)
    return guards


def main():
    run(["lake", "build", "nativeC"])
    with tempfile.TemporaryDirectory(prefix="vive-bounds-") as scratch:
        guards = check_programs(CORE / ".lake/build/bin/nativeC", os.environ.get("CC", "clang"), Path(scratch))
    for source, count in guards.items():
        print(f"{source.name}: {count} native bounds guards")
    # The two incoming paths both establish a valid index before the stable loop.
    assert guards[HERE / "loop.vive"] == 0
    assert guards[HERE / "literal.vive"] <= 1
    assert guards[HERE / "extent.vive"] <= 2
    assert guards[HERE / "stale.vive"] <= 2


if __name__ == "__main__":
    main()
