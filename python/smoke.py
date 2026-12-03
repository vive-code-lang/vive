"""Run with the installed wheel's Python, using -I and any working directory."""
import ctypes as C
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import vive

FIXTURES = Path(__file__).resolve().parents[1] / "core/tests/integration"
CC = os.environ.get("CC", "clang")
Word = C.c_uint64


def exercise(work):
    package = work / "packet"
    shutil.copytree(FIXTURES / "packages/mixed", package)
    product = work / "packet.so"

    def build():
        return vive.build(package, product, cc=CC, cache=work / "cache",
                          header=work / "packet.h")

    assert build()["objects"]
    assert not build()["objects"]
    accept = C.CDLL(str(product)).vive_packet_accept
    accept.restype = C.c_bool
    accept.argtypes = [C.POINTER(C.c_uint8), C.c_size_t, Word, C.POINTER(Word)]
    raw = bytearray([1, 0, 0, 0])
    data = (C.c_uint8 * len(raw)).from_buffer(raw)
    result = Word()
    for first, index, expected in ((1, 0, 1), (0, 0, 0), (1, 1, 0)):
        raw[0] = first
        assert accept(data, len(data), index, C.byref(result)) and result.value == expected

    src = work / "index.vive"
    shutil.copyfile(FIXTURES / "typed_modules/std_map.vive", src)
    subprocess.run([sys.executable, "-I", "-m", "vive", "check", src], check=True)
    metadata = vive.export(src, {"run": "vive_index"}, work)
    assert any(Path(name).resolve() == vive.stdlib / "map.vive" for name in metadata["sources"])
    lib = work / "index.so"
    subprocess.run([CC, "-std=c11", "-O2", "-shared", "-fPIC", "-pthread", "-I", vive.runtime,
                    work / "vive_index.c", vive.runtime / "runtime.c", "-lm", "-o", lib], check=True)
    run = C.CDLL(str(lib)).vive_index
    run.restype = C.c_bool
    run.argtypes = [Word, C.POINTER(Word)]
    assert run(91, C.byref(result)) and result.value == 91
    print("Mixed package, warm cache, borrowed bytes and installed map passed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        exercise(Path(directory))
