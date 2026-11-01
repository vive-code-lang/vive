"""Call the exported QOI word and byte-view procedures through their C ABI."""
import argparse
import ctypes as ct
import sys
import tempfile
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(HERE / "tests/unit"))
from qoi_wire import packet

CORE = HERE.parents[1] / "core"
SENTINEL = 0xDEADBEEF
WORD = ct.c_uint64
VIEW = [ct.c_void_p, ct.c_size_t]


def run(*args, data=None):
    return subprocess.run(args, input=data, stdout=subprocess.PIPE, check=True).stdout


class Codec:
    def __init__(self, temp, compiler, cc):
        sources = []
        for name in ["header", "info", "decode", "encode", "decode_frame", "encode_frame"]:
            src = temp / (name + ".c")
            with src.open("w") as stream:
                subprocess.run([compiler, "export", HERE / "qoi.vive", "qoi_" + name,
                                "vive_qoi_" + name], stdout=stream, check=True)
            sources.append(src)
        library = temp / "qoi.so"
        run(cc, "-std=c11", "-O2", "-shared", "-fPIC", "-I", CORE / "runtime",
            *sources, "-o", library)
        lib = ct.CDLL(str(library))
        self.header, self.decode, self.encode = lib.vive_qoi_header, lib.vive_qoi_decode, lib.vive_qoi_encode
        self.info = lib.vive_qoi_info
        self.decode_frame = lib.vive_qoi_decode_frame
        self.encode_frame = lib.vive_qoi_encode_frame
        for fn, args in [(self.header, VIEW), (self.info, VIEW), (self.decode, VIEW * 2),
                         (self.encode, VIEW * 2 + [WORD] * 2),
                         (self.decode_frame, VIEW * 2 + [WORD] * 3),
                         (self.encode_frame, VIEW * 2 + [WORD] * 6)]:
            fn.argtypes = [*args, ct.POINTER(WORD)]
            fn.restype = ct.c_bool

    def dimensions(self, src, valid=True):
        word = WORD(SENTINEL)
        assert self.header(src, len(src), ct.byref(word)) == valid
        if not valid:
            assert word.value == SENTINEL
        return word.value >> 32, word.value & 0xFFFFFFFF

    def frame(self, fn, src, capacity, *args, valid=True):
        # The codec can write a partial destination on error, but it cannot
        # publish a scalar result or write outside the destination view.
        dest = (ct.c_ubyte * (capacity + 16))(*([0xA5] * (capacity + 16)))
        word = WORD(SENTINEL)
        assert fn(src, len(src), ct.byref(dest, 8), capacity, *args, ct.byref(word)) == valid
        assert bytes(dest[:8]) == bytes(dest[-8:]) == b"\xa5" * 8
        if not valid:
            assert word.value == SENTINEL
            return
        assert word.value <= capacity
        return bytes(dest[8:8 + word.value])


def check_refusals(codec):
    # Valid header alone, corrupt fields, and the documented pixel bound.
    src = packet(1, 1, bytes.fromhex("ff 01 02 03 04"))
    assert codec.dimensions(packet(8000, 16000)[:14]) == (8000, 16000)
    for bad in [src[:13], b"nope" + src[4:], packet(0, 1), packet(1, 0),
                packet(0xFFFFFFFF, 0xFFFFFFFF), packet(400_000_000, 1), packet(1, 1, channels=2),
                packet(1, 1, space=2)]:
        codec.dimensions(bad, valid=False)
        codec.frame(codec.decode, bad, 4, valid=False)
    for op in ["", "fe", "fe 01 02", "ff 01 02 03", "a0", "c1", "c0 c0"]:
        codec.frame(codec.decode, packet(1, 1, bytes.fromhex(op)), 4, valid=False)
    for broken in [src[:-1], src[:-8], src[:-2] + b"\x01\x01", src[:-1] + b"\0", src + b"\0"]:
        codec.frame(codec.decode, broken, 4, valid=False)
    codec.frame(codec.decode, src, 3, valid=False)
    codec.frame(codec.encode, b"abc", 32, 1, 1, valid=False)
    codec.frame(codec.encode, bytes(4), 32, 0, 1, valid=False)
    codec.frame(codec.encode, bytes(4), 32, 2**32 + 1, 1, valid=False)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-c", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        check_refusals(Codec(Path(directory), args.native_c, args.cc))
