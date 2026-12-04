"""Borrow initialized octets at a call and observe partial writes on refusal."""
from pathlib import Path
import ctypes
import json
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
NATIVE = CORE / ".lake/build/bin/nativeC"
SOURCE = HERE / "main.vive"


def check(tmp):
    c = tmp / "loan.c"
    c.write_bytes(subprocess.check_output([NATIVE, "export", SOURCE, "run", "vive_loan"]))
    lib = tmp / "loan.so"
    subprocess.run([os.environ.get("CC", "clang"), "-O3", "-shared", "-fPIC", "-I", CORE/"runtime",
                    c, "-o", lib], check=True)
    call = ctypes.CDLL(str(lib)).vive_loan
    call.argtypes = [ctypes.c_uint64, ctypes.POINTER(ctypes.c_uint64)]
    call.restype = ctypes.c_bool
    for size, expected in enumerate([b"bc", b"ec", b"ex", b"ex", b"bc"]):
        value = int.from_bytes(expected, "little")
        result = json.loads(subprocess.check_output([NATIVE, "reference", SOURCE, "run", str(size)]))
        assert result == {"status": "ok", "result": value}, (size, result)
        out = ctypes.c_uint64()
        assert call(size, ctypes.byref(out)) and out.value == value, (size, out.value)

    bad = tmp / "alias.vive"
    body = SOURCE.read_text().replace("../../byte_buffer.vive", os.path.relpath(CORE/"std/byte_buffer.vive",tmp.resolve()))
    bad.write_text(body.replace("a b:bytes", "a:bytes, edit b:mutbytes")
                       .replace(", p.chunk.payload[1,size]", ", edit p.chunk.payload[1,size]"))
    refusal = subprocess.run([CORE/".lake/build/bin/vive", "check", bad], capture_output=True)
    assert refusal.returncode == 1 and b"shared place" in refusal.stderr, refusal.stderr

    for args in ("data[0,2],data[1,size]", "data,data", "part,part", "part,data"):
        bad.write_text(body.replace("  if try invoke", "  slice.open part data 0 4 ?\n  if try invoke")
                           .replace("data[0,1],data[1,size]", args))
        p = subprocess.run([CORE/".lake/build/bin/vive","check",bad], capture_output=True)
        assert p.returncode == 1 and any(msg in p.stderr for msg in (b"duplicate slot", b"expected mutbytes", b"live read", b"mutable window")), p.stderr


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
    print("Typed byte loans matched Reference and native, including preflight, partial writes and alias refusal")
