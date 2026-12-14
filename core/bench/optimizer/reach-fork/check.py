"""Compare fork joins with the raw machine and exercise the copied-buffer export boundary."""

import argparse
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
from native import check

SOURCE = HERE / "forks.vive"
EXPORTED = {"both_ok": 11, "both_failed": 11, "active_left": 41, "active_right": 36}
DYNAMIC = ("unknown", "other_entry")
MAIN = """import forks ({name})
pub proc main in data result scratch ok result:word err result:word !{{spawn}}
  owner.new data 1 else early
  call {name} -> completed failed
completed:
  release data
  return ok
failed:
  release data
  return err
early:
  set result 0
  return err
end
"""


def check_outcomes(backend, cc, work):
    (work / SOURCE.name).symlink_to(SOURCE)
    for name in (*EXPORTED, *DYNAMIC):
        source = work / f"{name}.vive"
        source.write_text(MAIN.format(name=name))
        exe = work / name
        check.compile_native(backend, cc, source, exe, "-O3")
        issued = {0: 1, 2: 1} if name == "active_right" else {0: 1}
        cases = [check.Case(source, (), "ok", {1: EXPORTED.get(name, 11)}, issued)]
        if name in DYNAMIC:
            cases.append(check.Case(source, ("--branch-false",), "ok", {1: 99}, issued))
        if name == "active_right":
            cases.append(check.Case(source, ("--deny", "2", "0"), "err", {1: 11}, {0: 1}))
        for case in cases:
            native = json.loads(check.run([exe, *case.args], timeout=10))
            raw = json.loads(check.run([backend, "reference", source, *case.args], timeout=10))
            check.verify(case, native, raw)


def check_exports(backend, cc, work):
    sources = []
    for name in (*DYNAMIC, *EXPORTED):
        result = subprocess.run([backend, "export", SOURCE, name, f"vive_{name}"],
                                capture_output=True, text=True, timeout=10)
        if name in DYNAMIC:
            assert result.returncode == 1 and "library operations (channel)" in result.stderr, (name, result)
        else:
            assert result.returncode == 0, (name, result.stderr)
            source = work / f"export-{name}.c"
            source.write_text(result.stdout)
            sources.append(source)

    library = work / "exports.so"
    check.run([cc, "-std=c11", "-O3", "-shared", "-fPIC", "-pthread", f"-I{check.RUNTIME}",
               *sources, check.RUNTIME / "runtime.c", "-o", library])
    exports = ctypes.CDLL(str(library))
    word = ctypes.c_uint64
    for name, expected in EXPORTED.items():
        fn = getattr(exports, f"vive_{name}")
        fn.restype = ctypes.c_bool
        fn.argtypes = [ctypes.POINTER(word), ctypes.c_size_t, ctypes.POINTER(word)]
        data, result = word(21), word(0)
        assert fn(ctypes.byref(data), 1, ctypes.byref(result)), name
        assert result.value == expected and data.value == 21, (name, result.value, data.value)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", type=Path, help="use an existing nativeC and its adjacent runtime")
    args = parser.parse_args()
    if args.backend:
        backend = args.backend.resolve()
        if (backend.parent / "runtime").is_dir():
            check.RUNTIME = backend.parent / "runtime"
    else:
        check.run(["lake", "build", "nativeC"])
        check.run(["lake", "env", "lean", "--run", HERE / "SilentReturns.lean"], timeout=30)
        backend = CORE / ".lake/build/bin/nativeC"
    cc = os.environ.get("CC", "clang")
    with tempfile.TemporaryDirectory(prefix="vive-reach-fork-") as tmp:
        check_outcomes(backend, cc, Path(tmp))
        check_exports(backend, cc, Path(tmp))
    print("Nine fork outcomes matched the raw machine. Four exports ran and two reachable channel paths were refused.")


if __name__ == "__main__":
    main()
