"""Compare the public FFmpeg RC4 ABI through the stock and checked implementations."""
import argparse
import ctypes as C
from itertools import product
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from upstream.packages.rc4 import library


class State(C.Structure):
    _fields_ = [("s", C.c_ubyte * 256), ("x", C.c_int), ("y", C.c_int)]


def build(stock, native, cc, work):
    src = (stock / "src").resolve()
    link = work / "link"
    link.mkdir()
    provider = library(link, native, cc, PORT.parents[1] / "core/runtime")
    path = Path("libavutil/rc4.c")
    (work / path.parent).mkdir()
    shutil.copyfile(src / path, work / path)
    subprocess.run(["git", "apply", "--include=libavutil/rc4.c", HERE / "ffmpeg.patch"], cwd=work, check=True)
    options = next(line.partition("=")[2] for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                   if line.startswith("EXTRALIBS-avutil="))
    result = []
    for name, source, flags in (("stock", src / path, []),
                                ("checked", work / path, ["-DCONFIG_LIBVIVE_RC4=1", provider])):
        shared = work / (name + ".so")
        subprocess.run([cc, "-O2", "-fPIC", "-shared", "-DHAVE_AV_CONFIG_H", "-I", stock, "-I", src,
                        "-I", src / "libavutil", "-I", link, source, *flags, stock / "libavutil/libavutil.a",
                        *shlex.split(options), "-o", shared], check=True)
        api = C.CDLL(str(shared))
        api.av_rc4_alloc.argtypes, api.av_rc4_alloc.restype = [], C.c_void_p
        api.av_free.argtypes, api.av_free.restype = [C.c_void_p], None
        api.av_rc4_init.argtypes = [C.c_void_p, C.c_void_p, C.c_int, C.c_int]
        api.av_rc4_init.restype = C.c_int
        api.av_rc4_crypt.argtypes = [C.c_void_p, C.c_void_p, C.c_void_p, C.c_int, C.c_void_p, C.c_int]
        api.av_rc4_crypt.restype = None
        result.append(api)
    return result


def vectors(apis):
    # RFC 6229, section 2, first key, offset 0 and offset 4096.
    for api in apis:
        state = api.av_rc4_alloc()
        try:
            assert C.string_at(state, C.sizeof(State)) == bytes(C.sizeof(State))
            assert api.av_rc4_init(state, bytes(range(1, 6)), 40, 1) == 0
            output = C.create_string_buffer(4112)
            pos = 0
            for n in (1, 15, 243, 0, 3837, 16):
                api.av_rc4_crypt(state, C.byref(output, pos), None, n, None, 0)
                pos += n
            assert output.raw[:16].hex() == "b2396305f03dc027ccc3524a0a1118a8"
            assert output.raw[4096:4112].hex() == "ff25b58995996707e51fbdf08b34d875"
        finally:
            api.av_free(state)


def compare(apis):
    memory = bytes((i * 123 + (i >> 5)) & 255 for i in range(1536))
    ctx = 384
    key = bytes(range(256))
    outputs = (None, ctx - 301, ctx - 1, ctx, ctx + 1, ctx + 127, ctx + 251,
               ctx + 255, ctx + 258, ctx + 336, ctx + 600)
    count = 0

    def trace(api, keypos, bits, dst, src, n):
        block = C.create_string_buffer(memory, len(memory))
        def at(offset):
            return C.byref(block, offset) if offset is not None else None
        code = api.av_rc4_init(at(ctx), key if keypos is None else at(keypos), bits, 1)
        if not code:
            api.av_rc4_crypt(at(ctx), at(dst), at(src), n, at(40), 1)
            api.av_rc4_crypt(at(ctx), at(1500), None, 32, None, 0)
        return code, block.raw

    def check(*args):
        nonlocal count
        a, b = (trace(api, *args) for api in apis)
        assert a == b, args
        count += 1

    # Keys can straddle the permutation or its native x/y fields. FFmpeg
    # consumes up to 256 bytes even for a zero or negative byte-aligned bit count.
    for keypos, bits in product((None, ctx-16, ctx, ctx+63, ctx+252, ctx+258, ctx+300),
                                (-8, 0, 7, 8, 16, 64, 128, 2040, 2048, 2080)):
        check(keypos, bits, 700, 900, 32)
    for dst, src, n in product(outputs[1:], outputs, (-3, 0, 1, 11, 257, 333)):
        check(None, 128, dst, src, n)
    # Exercise byte-sized load and writeback of caller-authored public x/y.
    for api in apis:
        state = State()
        state.x, state.y = -1, 0x1234
        api.av_rc4_crypt(C.byref(state), None, None, 0, None, 0)
        assert (state.x, state.y) == (255, 52)
    print(f"{count} public API traces matched including canaries, full state and continuation; "
          "RFC 6229 keystream matched at offsets 0 and 4096")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path, help="pinned FFmpeg configured build directory")
    p.add_argument("--native", type=Path, default=PORT.parents[1] / "core/.lake/build/bin/nativeC")
    p.add_argument("--cc", default="cc")
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        apis = build(args.stock.resolve(), args.native.resolve(), args.cc, Path(temp))
        vectors(apis)
        compare(apis)
