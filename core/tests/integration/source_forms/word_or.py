"""Exercise word-mask union in the Core interpreter, native C and Rust host."""
import ctypes
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

CORE = Path(__file__).resolve().parents[3]
TOOLS = CORE / ".lake/build/bin"
RUNTIME = CORE / "runtime"
CC = os.environ.get("CC", "cc")
CASES = [(0, 0), (1, 1), (5, 10), (0x80000000, 0x80000001),
         (1 << 63, 0x80000005), (2**64 - 1, 1 << 63)]
SOURCE = Path(__file__).with_suffix(".vive")


def output(*args):
    return subprocess.check_output(args, text=True)

with TemporaryDirectory() as scratch:
    root = Path(scratch)
    unit = root / "mask.c"
    unit.write_text(output(TOOLS / "nativeC", "export", SOURCE, "combine", "vive_mask"))
    so = root / "mask.so"
    subprocess.run([CC, "-std=c11", "-O2", "-shared", "-fPIC", "-I", RUNTIME, unit, "-o", so], check=True)
    mask = ctypes.CDLL(str(so)).vive_mask
    word = ctypes.c_uint64
    mask.argtypes = [word, word, ctypes.POINTER(word)]
    mask.restype = ctypes.c_bool
    for a, b in CASES:
        reference = json.loads(output(TOOLS / "vive", "run", SOURCE, "combine", str(a), str(b)))
        result = word()
        assert mask(a, b, ctypes.byref(result))
        assert reference == {"status": "ok", "result": a | b} and result.value == a | b

    reference = json.loads(output(TOOLS / "vive", "run", SOURCE, "--observe"))
    unit.write_text(output(TOOLS / "nativeC", "--observe", SOURCE))
    exe = root / "observed"
    subprocess.run([CC, "-std=c11", "-O2", "-pthread", "-DVIVE_OBSERVE=1", "-I", RUNTIME,
                    unit, RUNTIME / "runtime.c", "-o", exe], check=True)
    assert json.loads(output(exe)) == reference
    assert [slot["word"] for slot in reference["rows"]] == [2**63 | 0x80000005] * 3

    unit = root / "mask.rs"
    assertions = [f"assert_eq!(evaluate({a}, {b}), Some({a | b}));" for a, b in CASES]
    unit.write_text(output(CORE / "tools/rust_host.py", "export", SOURCE, "combine") +
                    "fn main() {\n" + "\n".join(assertions) + "\n}\n")
    exe = root / "mask-rust"
    subprocess.run([CORE / "tools/rust_host.py", "rustc", "--edition=2021", "-O", unit, "-o", exe], check=True)
    subprocess.run([exe], check=True)
print("Word masks agreed in checked execution, native C and its Rust binding.")
