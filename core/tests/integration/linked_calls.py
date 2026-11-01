"""Exercise mixed Core calls through admission, reference execution and the native ABIs."""
import ctypes
import json
import os
from pathlib import Path
import subprocess
import tempfile

CORE = Path(__file__).resolve().parents[2]
TOOLS = CORE / ".lake/build/bin"
FIXTURES = Path(__file__).with_suffix("")
ROOT = FIXTURES / "main.vive"


def run(*args):
    result = subprocess.run(args, capture_output=True, text=True)
    if result.returncode:
        raise AssertionError(f"{args} failed with {result.returncode}\n{result.stderr}")
    return result.stdout


def main():
    vive, native = TOOLS / "vive", TOOLS / "nativeC"
    run(vive, "check-exe", ROOT)
    observed = json.loads(run(vive, "run", ROOT))
    assert observed["status"] == "ok" and [row["word"] for row in observed["rows"]] == [7, 8]
    for name, arg, expected in [("increment", 99, 100), ("run_twice", 99, 198), ("run_twice", 100, None)]:
        result = {"status": "err" if expected is None else "ok", "result": expected}
        assert json.loads(run(vive, "run", ROOT, name, str(arg))) == result
        assert json.loads(run(native, "reference", ROOT, name, str(arg))) == result
    interface = json.loads(run(TOOLS / "declarations", ROOT))
    assert {entry["name"] for entry in interface["procedures"]} == {"increment", "run_twice"}

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        cc = os.environ.get("CC", "cc")
        flags = ["-O2", "-std=c11", "-pthread", "-I", CORE / "runtime"]
        runtime = CORE / "runtime/runtime.c"
        program = work / "main.c"
        program.write_text(run(native, ROOT))
        run(cc, *flags, "-DVIVE_OBSERVE=1", program, runtime, "-o", work / "main")
        assert json.loads(run(work / "main")) == observed

        units = work / "exports"
        run(native, "export-many", ROOT, units, "bump", "vive_bump", "run_twice", "vive_twice")
        lib = work / "calls.so"
        run(cc, *flags, "-fPIC", "-shared", *sorted(units.glob("*.c")), runtime, "-o", lib)
        api = ctypes.CDLL(str(lib))
        word = ctypes.c_uint64
        api.vive_twice.argtypes = [word, ctypes.POINTER(word)]
        api.vive_twice.restype = ctypes.c_bool
        api.vive_bump.argtypes = [ctypes.POINTER(word), ctypes.c_size_t, ctypes.POINTER(word)]
        api.vive_bump.restype = ctypes.c_bool
        out = word(0)
        assert api.vive_twice(99, ctypes.byref(out)) and out.value == 198
        assert not api.vive_twice(100, ctypes.byref(out)) and out.value == 198
        backing = (word * 2)(41, 99)
        assert api.vive_bump(backing, 2, ctypes.byref(out)) and out.value == 42
        assert tuple(backing) == (41, 99)
        assert not api.vive_bump(None, 0, ctypes.byref(out)) and out.value == 42

        (work / "main.vive").write_text(ROOT.read_text())
        leaves = (FIXTURES / "words.vive").read_text()
        byte_leaf = (
            "import storage\nproc increment in input:bytes out?:word ok = out err =\n"
            "  bytes.len out input\n  return ok\nend\n"
        )
        for source, reason in [
            (leaves.replace("proc increment", "private proc increment"), "increment"),
            (byte_leaf, "matching frame"),
            (leaves.replace("add out input 1", "set input 0\n  add out input 1"), "matching frame"),
        ]:
            (work / "words.vive").write_text(source)
            run(vive, "check", work / "words.vive")
            refused = subprocess.run([vive, "check", work / "main.vive"], capture_output=True, text=True)
            assert refused.returncode == 1 and reason in refused.stderr, refused.stderr

        # An import in a sibling file cannot change an unannotated frame's vocabulary.
        (work / "words.vive").write_text(leaves)
        (work / "choice.vive").write_text(
            "proc choice in - ok = err =\n  branch yes no\nyes:\n  return ok\nno:\n  return err\nend\n"
        )
        (work / "main.vive").write_text("import choice.vive\n" + ROOT.read_text())
        run(vive, "check", work / "main.vive")
        (work / "main.vive").write_text(ROOT.read_text() + (work / "choice.vive").read_text())
        run(vive, "check", work / "main.vive")
        (work / "main.vive").write_text("import choice.vive\n" + ROOT.read_text())
        (work / "choice.vive").write_text("import nonexistent\n")
        bad_import = subprocess.run([vive, "check", work / "main.vive"], capture_output=True, text=True)
        assert bad_import.returncode == 1 and "nonexistent" in bad_import.stderr, bad_import.stderr
    print("Mixed calls matched the reference, executable and both C export ABIs.")


if __name__ == "__main__":
    main()
