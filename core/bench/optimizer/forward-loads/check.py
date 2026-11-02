"""Exercise native load forwarding against the raw machine and a word-level oracle."""

import ctypes
import json
import os
from pathlib import Path
import sys
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
sys.path.insert(0, str(CORE / "bench"))
from native.check import Case, run, verify

MASK = 2**64 - 1


def mirror_result(words):
    if not words or words[0] > len(words):
        return None
    digest = 0
    for word in words[1:words[0]]:
        digest = ((digest * 33) ^ (digest + 2 * word)) & MASK
    return digest


def check(backend, runtime, work):
    compiler = os.environ.get("CC", "clang")
    flags = [compiler, "-O3", "-std=c11", "-pthread", f"-I{runtime}"]
    source = HERE / "invalidate.vive"
    generated = work / "invalidate.c"
    generated.write_text(run([backend, "--observe", source]))
    exe = work / "invalidate"
    run([*flags, "-DVIVE_OBSERVE=1", generated, runtime / "runtime.c", "-o", exe])
    cases = [
        Case(source, (), "ok", {5: 93}, {0: 1, 1: 1}),
        Case(source, ("--branch-false",), "ok", {5: 101}, {0: 1, 1: 1}),
        Case(source, ("--allocation-fails",), "err", {}, {}),
        Case(source, ("--deny", "1", "0"), "err", {}, {0: 1}),
    ]
    for case in cases:
        native = json.loads(run([exe, *case.args], timeout=10))
        reference = json.loads(run([backend, "reference", source, "--observe", *case.args], timeout=10))
        verify(case, native, reference)

    generated = work / "mirror.c"
    generated.write_text(run([backend, "export", HERE / "mirror.vive", "mirror", "vive_mirror"]))
    library = work / "mirror.so"
    run([*flags, "-shared", "-fPIC", generated, runtime / "runtime.c", "-o", library])
    word = ctypes.c_uint64
    mirror = ctypes.CDLL(str(library)).vive_mirror
    mirror.argtypes = [ctypes.POINTER(word), ctypes.c_size_t, ctypes.POINTER(word)]
    mirror.restype = ctypes.c_bool
    inputs = [(), (0,), (1,), (2, MASK), (3, MASK, 2**63, 9), (5, 8, 13), (MASK,)]
    for words in inputs:
        data = (word * len(words))(*words)
        expected = mirror_result(words)
        result = word(123)
        assert mirror(data, len(words), ctypes.byref(result)) == (expected is not None), words
        assert result.value == (123 if expected is None else expected), words
        assert tuple(data) == words
    print(f"{len(cases)} executions matched Core and {len(inputs)} exports matched the word oracle.")


if __name__ == "__main__":
    run(["lake", "build", "nativeC"])
    with tempfile.TemporaryDirectory(prefix="vive-forward-loads-") as directory:
        check(CORE / ".lake/build/bin/nativeC", CORE / "runtime", Path(directory))
