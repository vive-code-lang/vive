"""Check cursor bounds on raw-machine and copied-buffer executions."""
import argparse
import ctypes
from itertools import product
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SUITE = HERE.parent
CORE = SUITE.parents[1]
sys.path.insert(0, str(CORE / "bench"))
from native.check import run
from optimizer.holdout.check import MASK, Pointer, Word, oracle as compact


def odd(words):
    if not words or words[0] > len(words) - 1:
        return None
    kept = [word for word in words[1:1 + words[0]] if word & 1]
    result = len(kept)
    for word in kept:
        result = (33 * result ^ word) & MASK
    return result


def entry(backend, runtime, work, source, name):
    generated = work / f"{name}.c"
    generated.write_text(run([backend, "export", source, name, "vive_probe"]))
    lib = work / f"{name}.so"
    run([os.environ.get("CC", "clang"), "-O3", "-std=c11", "-shared", "-fPIC", "-pthread",
         f"-I{runtime}", generated, runtime / "runtime.c", "-o", lib])
    fn = ctypes.CDLL(str(lib)).vive_probe
    fn.argtypes, fn.restype = [Pointer, ctypes.c_size_t, Pointer], ctypes.c_bool
    return fn


def check_call(fn, words, expected):
    data, result = (Word * len(words))(*words), Word(0xBEEF)
    ok = fn(data, len(words), ctypes.byref(result))
    assert (ok, result.value, tuple(data)) == (
        expected is not None, 0xBEEF if expected is None else expected, words), (words, expected)


def raw(source, name, inputs, *flags):
    rows = run(["lake", "env", "lean", "--run", SUITE / "reach-memory/Reference.lean",
                source, name, *flags, *(",".join(map(str, xs)) for xs in inputs)], timeout=60)
    return [None if line == "err" else int(line) for line in rows.splitlines()]


def input_cases():
    yield ()
    for size in range(5):
        for payload in product((0, 1, MASK), repeat=size):
            for length in sorted({0, size, size + 1, MASK}):
                yield (length, *payload)


def check_exports(backend, runtime, work):
    inputs = list(input_cases())
    directed = [(), (0,), (1,), (2, 7), (0, MASK), (3, 1, 1, MASK), (4, 1, 1, 2, 1), (MASK, 1)]
    for source, name, oracle in [(SUITE / "holdout/compact.vive", "compact", compact),
                                 (HERE / "select-odd.vive", "select_odd", odd)]:
        fn = entry(backend, runtime, work, source, name)
        for words in inputs:
            check_call(fn, words, oracle(words))
        # The native allocator rejects MAX words. Give the raw machine the
        # same denial before it attempts to construct that mathematical array.
        if name == "select_odd":
            observed = raw(source, name, directed[:-1]) + raw(source, name, directed[-1:], "deny")
        else:
            observed = raw(source, name, directed)
        assert observed == list(map(oracle, directed))

    for name in ["wrap", "missing", "stale_index", "stale_owner", "cross_call", "cross_fork"]:
        source = HERE / "unsafe.vive"
        fn = entry(backend, runtime, work, source, name)
        expected = raw(source, name, directed)
        assert expected[2] is None, name  # A one-word input containing 1 takes the checked failure edge.
        for words, result in zip(directed, expected, strict=True):
            check_call(fn, words, result)
    return 2 * len(inputs), 8 * len(directed)


def check_guard(backend, runtime, work):
    # An unreachable library operation may be omitted from a word-buffer export.
    text = (HERE / "select-odd.vive").read_text()
    store = "store work kept word else drop"
    guarded = work / "guarded.vive"
    guarded.write_text("import channel\n" + text.replace(store, store.replace("else drop", "else channel"))
                       .replace("drop:\n", "channel:\n  channel.peer-closed -> drop drop\ndrop:\n"))
    probe = entry(backend, runtime, work, guarded, "select_odd")
    for words in [(0,), (4, 11, 2, 7, 1), (2, 7)]:
        check_call(probe, words, odd(words))

    # A failing read still has an observable effect and cannot be elided.
    failing = work / "failing.vive"
    compact_text = (SUITE / "holdout/compact.vive").read_text()
    failing.write_text("import channel\n" + compact_text.replace("load word data read else failed",
                       "load word data read else channel").replace("failed:\n",
                       "channel:\n  channel.peer-closed -> failed failed\nfailed:\n"))
    result = subprocess.run([backend, "export", failing, "compact", "vive_probe"], capture_output=True, text=True)
    assert result.returncode == 1 and "library operations (channel)" in result.stderr, result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--backend", type=Path)
    cli.add_argument("--runtime", type=Path, default=CORE / "runtime")
    opts = cli.parse_args()
    if opts.backend is None:
        run(["lake", "build", "nativeC"])
    backend = (opts.backend or CORE / ".lake/build/bin/nativeC").resolve()
    with tempfile.TemporaryDirectory(prefix="vive-cursor-") as tmp:
        calls, machine = check_exports(backend, opts.runtime.resolve(), Path(tmp))
        check_guard(backend, opts.runtime.resolve(), Path(tmp))
        print(f"{calls} ABI cases matched independent algorithms; {machine} inputs matched raw Core.")
