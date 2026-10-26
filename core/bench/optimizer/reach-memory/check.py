"""Check memory control flow in the copied-buffer ABI and ordinary Core executables."""

import ctypes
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

MASK = (1 << 64) - 1


def updated(words):
    cells = list(words)
    if len(cells) < 2:
        return None
    i = cells[0]
    before, after = 73, 31
    if i < len(cells):
        before = cells[i]
        cells[i] = after = 19
    return (101 * before + after + cells[0] + cells[1]) & MASK


def check_programs(backend, cc, work):
    bounds, forward, join, effects, replace = (HERE / f"{name}.vive" for name in
                                               ("bounds-only", "forwarded-load", "join", "effects", "replacement"))
    cases = [
        Case(bounds, (), "ok", {1: 0}, {0: 1, 2: 1}),
        Case(bounds, ("--deny", "2", "0"), "err", {}, {0: 1}),
        Case(forward, (), "ok", {1: 0}, {0: 1}),
        Case(join, (), "ok", {1: 77}, {0: 1, 2: 1}),
        Case(join, ("--branch-false",), "ok", {1: 77}, {0: 1, 2: 1}),
        Case(effects, (), "ok", {1: updated((1, 7))}, {0: 1}),
        Case(effects, ("--branch-false",), "ok", {1: updated((3, 7))}, {0: 1}),
        Case(replace, (), "err", {1: 103}, {0: 1, 2: 1}, (2, 1, 0)),
        Case(replace, ("--deny", "2", "0"), "err", {1: 0}, {0: 1}),
    ]
    for source in (bounds, forward, join, effects, replace):
        exe = work / source.stem
        compile_native(backend, cc, source, exe, "-O3")
        for case in (c for c in cases if c.source == source):
            result = json.loads(run([exe, *case.args], timeout=10))
            reference = json.loads(run([backend, "reference", source, *case.args], timeout=10))
            verify(case, result, reference)
    return len(cases)


def check_exports(backend, cc, work):
    inputs = ((), (0,), (37,), (0, 8), (1, 11), (3, 7), (MASK, 9), (2, 0, MASK))
    word = ctypes.c_uint64
    exports = [("bounds-only", lambda _: 0), ("forwarded-load", lambda xs: xs[0] if xs else None),
               ("join", lambda _: 77), ("effects", updated)]
    for name, oracle in exports:
        source = HERE / f"{name}.vive"
        generated = work / f"{name}.c"
        generated.write_text(run([backend, "export", source, "probe", "vive_probe"]))
        so = work / f"{name}.so"
        run([cc, "-std=c11", "-O3", "-pthread", "-shared", "-fPIC", "-Wl,-z,defs", f"-I{CORE / 'runtime'}",
             generated, CORE / "runtime/runtime.c", "-o", so])
        probe = ctypes.CDLL(str(so)).vive_probe
        probe.argtypes = [ctypes.POINTER(word), ctypes.c_size_t, ctypes.POINTER(word)]
        probe.restype = ctypes.c_bool
        raw = run(["lake", "env", "lean", "--run", HERE / "Reference.lean", source, "probe",
                   *(",".join(map(str, words)) for words in inputs)]).splitlines()
        for words, raw_value in zip(inputs, raw, strict=True):
            data = (word * len(words))(*words)
            result = word(57)
            expected = oracle(words)
            assert raw_value == ("err" if expected is None else str(expected)), (name, words, raw_value)
            assert probe(data, len(words), ctypes.byref(result)) == (expected is not None), (name, words)
            assert result.value == (57 if expected is None else expected), (name, words, result.value)
            assert tuple(data) == words, (name, words)
    rejected = subprocess.run([backend, "export", HERE / "replacement.vive", "probe", "vive_probe"],
                              cwd=CORE, capture_output=True, text=True, timeout=10)
    assert rejected.returncode == 1 and "library operations (channel)" in rejected.stderr, rejected
    return len(exports) * len(inputs)


if __name__ == "__main__":
    run(["lake", "build", "nativeC"])
    compiler = CORE / ".lake/build/bin/nativeC"
    with tempfile.TemporaryDirectory(prefix="vive-reach-memory-") as tmp:
        cc = os.environ.get("CC", "clang")
        programs = check_programs(compiler, cc, Path(tmp))
        exports = check_exports(compiler, cc, Path(tmp))
    print(f"{programs} ordinary runs and {exports} exported calls matched Core and independent oracles.")
