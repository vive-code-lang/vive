"""Exercise word-mask union in the Values interpreter, native C and Rust host."""
import ctypes
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

CORE = Path(__file__).resolve().parents[2]
TOOLS = CORE / ".lake/build/bin"
RUNTIME = CORE / "runtime"
CC = os.environ.get("CC", "cc")
CASES = [(0, 0), (1, 1), (5, 10), (0x80000000, 0x80000001),
         (1 << 63, 0x80000005), (2**64 - 1, 1 << 63)]
VALUE = """import storage
proc combine in a:word b:word result?:word ok = result err =
  or result a b
  return ok
end
"""
SYSTEM = """proc main in result zero same ok result:word zero:word same:word err -
  set result 9223372036854775808
  set zero 2147483653
  or result result zero
  or zero result 0
  or same result result
  return ok
end
"""
HOST = """proc combine in a:word b:word result ok result:word err result:word
  or result a b
  return ok
end
"""

def output(*args):
    return subprocess.check_output(args, text=True)

with TemporaryDirectory() as scratch:
    root = Path(scratch)
    path, unit = root / "mask.vive", root / "mask.c"
    path.write_text(VALUE)
    unit.write_text(output(TOOLS / "nativeC", "export", path, "combine", "vive_mask"))
    so = root / "mask.so"
    subprocess.run([CC, "-std=c11", "-O2", "-shared", "-fPIC", "-I", RUNTIME, unit, "-o", so], check=True)
    mask = ctypes.CDLL(str(so)).vive_mask
    word = ctypes.c_uint64
    mask.argtypes = [word, word, ctypes.POINTER(word)]
    mask.restype = ctypes.c_bool
    for a, b in CASES:
        reference = json.loads(output(TOOLS / "vive", "run", path, "combine", str(a), str(b)))
        result = word()
        assert mask(a, b, ctypes.byref(result))
        assert reference == {"status": "ok", "result": a | b} and result.value == a | b

    path.write_text(SYSTEM)
    reference = json.loads(output(TOOLS / "vive", "run", path))
    unit.write_text(output(TOOLS / "nativeC", path))
    exe = root / "system"
    subprocess.run([CC, "-std=c11", "-O2", "-pthread", "-DVIVE_OBSERVE=1", "-I", RUNTIME,
                    unit, RUNTIME / "runtime.c", "-o", exe], check=True)
    assert json.loads(output(exe)) == reference
    assert [slot["word"] for slot in reference["rows"]] == [2**63 | 0x80000005] * 3

    path.write_text(HOST)
    unit = root / "host.rs"
    assertions = [f"assert_eq!(evaluate::<H>({a}, {b}), (true, {a | b}));" for a, b in CASES]
    unit.write_text(output(TOOLS / "nativeRust", "export", path, "combine") +
                    "struct H; impl Host for H {}\nfn main() {\n" + "\n".join(assertions) + "\n}\n")
    exe = root / "host"
    subprocess.run(["rustc", "--edition=2021", "-O", unit, "-o", exe], check=True)
    subprocess.run([exe], check=True)
print("word masks agreed in Values, the System reference machine, native C and Rust")
