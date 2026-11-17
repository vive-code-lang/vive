"""Compare the registered AVUtil TEA/XTEA APIs, chaining state and aliased bytes."""
import argparse
import ctypes as C
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from upstream.packages.tea import library


def load(path):
    lib = C.CDLL(str(path))
    ptr = C.c_void_p
    for name in ("tea", "xtea", "xtea_le"):
        init = getattr(lib, "av_" + name + "_init")
        init.argtypes, init.restype = [ptr, ptr] + ([C.c_int] if name == "tea" else []), None
        crypt = getattr(lib, "av_" + name + "_crypt")
        crypt.argtypes, crypt.restype = [ptr, ptr, ptr, C.c_int, ptr, C.c_int], None
    for name in ("tea", "xtea"):
        alloc = getattr(lib, "av_" + name + "_alloc")
        alloc.argtypes, alloc.restype = [], ptr
    lib.av_free.argtypes, lib.av_free.restype = [ptr], None
    return lib


def init(lib, kind, ctx, key, rounds):
    entry = getattr(lib, "av_" + kind + "_init")
    entry(ctx, key, *([rounds] if kind == "tea" else []))


def compare(libs):
    assert [C.c_int.in_dll(lib, "av_tea_size").value for lib in libs] == [68, 68]
    cases = 0
    payload = bytes((i * 137 + i // 7 + 13) & 255 for i in range(640))
    for kind in ("tea", "xtea", "xtea_le"):
        for lib in libs:
            ctx = getattr(lib, "av_" + kind.partition("_")[0] + "_alloc")()
            assert ctx
            init(lib, kind, ctx, bytes(16), 64)
            f = getattr(lib, "av_" + kind + "_crypt")
            buf = C.create_string_buffer(8)
            f(ctx, buf, buf, 1, None, 0)
            known = {"tea": "41ea3a0a94baa940", "xtea": "dee9d4d8f7131ed9",
                     "xtea_le": "d8d4e9ded91e13f7"}
            assert buf.raw.hex() == known[kind], (kind, buf.raw.hex())
            f(ctx, buf, buf, 1, None, -1)
            assert buf.raw == bytes(8)
            f(None, None, None, 0, None, 1)
            lib.av_free(ctx)

        # FFmpeg reads and writes the four key words successively.
        for key_at in range(109, 203):
            states = []
            for lib in libs:
                data = C.create_string_buffer(payload, len(payload))
                init(lib, kind, C.byref(data, 128), C.byref(data, key_at), 63)
                states.append(data.raw)
            assert states[0] == states[1], (kind, "key", key_at)
            cases += 1

        for key_mode in (("tea",) if kind == "tea" else ("xtea", "xtea_le")):
            for rounds in ((-2147483648, -1, 0, 1, 2, 15, 16, 31, 63, 64, 65, 96)
                           if kind == "tea" else (64,)):
                for decrypt in (False, True):
                    # Keep stock memcpy's source and destination disjoint.
                    # The IV may legally overlap input during encryption or
                    # output during decryption, including across blocks.
                    layouts = [(244, 312, None), (244, 312, 360), (244, 244, None),
                               (244, 244, 360), (244, 312, 130), (136, 320, 360),
                               (122, 126, None), (136, 129, 368), (256, 132, 360)]
                    layouts += [(244, 244 + d, chain) for d in range(-9, 10)
                                for chain in (None, 360)]
                    layouts += ([(256, 312, 314), (256, 128, 135)] if decrypt else
                                [(312, 256, 314), (130, 256, 131)])
                    for src, dst, iv in layouts:
                        outputs = []
                        for lib in libs:
                            data = C.create_string_buffer(payload, len(payload))
                            ptr = lambda i: None if i is None else C.byref(data, i)
                            init(lib, key_mode, ptr(128), ptr(456), rounds)
                            crypt = getattr(lib, "av_" + kind + "_crypt")
                            crypt(ptr(128), ptr(dst), ptr(src), 4, ptr(iv), decrypt)
                            # A separate call consumes the resulting IV and key.
                            crypt(ptr(128), ptr(400), ptr(336), 1, ptr(iv), decrypt)
                            outputs.append(data.raw)
                        assert outputs[0] == outputs[1], (kind, key_mode, rounds, decrypt, src, dst, iv)
                        cases += 1
    # With zero rounds, the first block can set the next block's round count.
    states = []
    for lib in libs:
        data = C.create_string_buffer(payload, len(payload))
        ptr = lambda i: C.byref(data, i)
        init(lib, "tea", ptr(128), ptr(456), 0)
        C.memmove(ptr(256), (4).to_bytes(4, sys.byteorder), 4)
        lib.av_tea_crypt(ptr(128), ptr(192), ptr(256), 2, None, 0)
        assert data.raw[200:208] != payload[264:272]
        states.append(data.raw)
    assert states[0] == states[1]
    cases += 1
    print(f"{cases} stock/Surface context, block, chaining and alias comparisons matched")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source", type=Path, required=True)
    p.add_argument("--build", type=Path, required=True, help="configured stock static FFmpeg build")
    p.add_argument("--core", type=Path, default=PORT.parents[1] / "core")
    p.add_argument("--cc", default="clang")
    p.add_argument("--local-exports", action="store_true")
    a = p.parse_args()
    src, build = a.source.resolve(), a.build.resolve()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        units = [Path("libavutil") / (name + ".c") for name in ("tea", "xtea")]
        (work / "libavutil").mkdir()
        for unit in units:
            shutil.copyfile(src / unit, work / unit)
        subprocess.run(["git", "apply", "--exclude=configure", HERE / "ffmpeg.patch"], cwd=work, check=True)
        archive = library(work, a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime",
                          local_exports=a.local_exports)
        config = (build / "ffbuild/config.mak").read_text().splitlines()
        deps = next((shlex.split(s.partition("=")[2]) for s in config
                     if s.startswith("EXTRALIBS-avutil=")), ["-lm"])
        stock = build / "libavutil/libavutil.a"
        flags = [a.cc, "-std=c11", "-O2", *(f"-I{d}" for d in (work, build, src, src / "libavutil"))]
        libs = []
        for mode in ("stock", "checked"):
            objs = [build / unit.with_suffix(".o") for unit in units]
            if mode == "checked":
                objs = [work / unit.with_suffix(".o") for unit in units]
                for unit, obj in zip(units, objs):
                    subprocess.run([*flags, "-fPIC", "-DCONFIG_LIBVIVE_TEA=1", "-c", work / unit,
                                    "-o", obj], check=True)
            so = work / (mode + ".so")
            subprocess.run([a.cc, "-shared", *objs, *([archive] if mode == "checked" else []),
                            stock, *deps, "-o", so], check=True)
            libs.append(load(so))
            # Upstream vector and CBC tests exercise both endian interfaces.
            for unit in units:
                test = work / (mode + "-" + unit.stem)
                subprocess.run([*flags, src / "libavutil/tests" / unit.name, *objs,
                                *([archive] if mode == "checked" else []), stock, *deps, "-o", test],
                               check=True)
                subprocess.run([test], check=True)
        compare(libs)


if __name__ == "__main__":
    main()
