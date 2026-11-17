"""Compare FFmpeg's public Blowfish API, exposed schedule, and aliased buffers."""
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
from upstream.packages.blowfish import library

SIZE = (18 + 4 * 256) * C.sizeof(C.c_uint32)


def load(path):
    lib = C.CDLL(str(path))
    ptr = C.c_void_p
    for name, args, result in (
        ("av_blowfish_alloc", [], ptr), ("av_free", [ptr], None),
        ("av_blowfish_init", [ptr, ptr, C.c_int], None),
        ("av_blowfish_crypt_ecb", [ptr, ptr, ptr, C.c_int], None),
        ("av_blowfish_crypt", [ptr, ptr, ptr, C.c_int, ptr, C.c_int], None),
    ):
        proc = getattr(lib, name)
        proc.argtypes, proc.restype = args, result
    return lib


def compare(stock, checked):
    libs = (stock, checked)
    pattern = bytes((43 * i + 29 * (i // 7)) & 255 for i in range(SIZE + 512))
    ctx_at = 128
    seen = 0

    def run(operation, initial=pattern):
        results = []
        for lib in libs:
            arena = C.create_string_buffer(initial, len(initial))
            ptr = lambda n: None if n is None else C.byref(arena, n)
            operation(lib, ptr)
            results.append(arena.raw)
        if results[0] != results[1]:
            at = next(i for i, (a, b) in enumerate(zip(*results)) if a != b)
            raise AssertionError(f"difference at byte {at}, case {seen}")
        return results[0]

    for lib in libs:
        ctx = lib.av_blowfish_alloc()
        assert ctx and C.string_at(ctx, SIZE) == bytes(SIZE)
        lib.av_blowfish_init(ctx, bytes(8), 8)
        block = C.create_string_buffer(8)
        lib.av_blowfish_crypt(ctx, block, block, 1, None, 0)
        assert block.raw.hex() == "4ef997456198dd78"
        lib.av_blowfish_crypt(ctx, block, block, 1, None, 1)
        assert block.raw == bytes(8)
        lib.av_blowfish_crypt(None, None, None, 0, None, 0)
        lib.av_free(ctx)

    for length in (-1, 0, 1, 3, 8, 16, 24, 56, 71, 72, 73, 101):
        for at in (8, ctx_at - 7, ctx_at, ctx_at + 3, ctx_at + 69,
                   ctx_at + 72, ctx_at + 1100, ctx_at + SIZE - 5):
            run(lambda lib, ptr: lib.av_blowfish_init(ptr(ctx_at), ptr(at), length))
            seen += 1
    initial = run(lambda lib, ptr: lib.av_blowfish_init(ptr(ctx_at), ptr(3), 32))

    for left in (0, ctx_at, ctx_at + 20, ctx_at + 72, ctx_at + SIZE - 4):
        for right in (left, 4, ctx_at + 24, ctx_at + 1300, ctx_at + SIZE + 8):
            for decrypt in (0, -1):
                run(lambda lib, p: lib.av_blowfish_crypt_ecb(
                    p(ctx_at), p(left), p(right), decrypt), initial)
                seen += 1

    for decrypt in (0, 1):
        src = SIZE + 192
        layouts = [(src, src + delta, iv) for delta in range(-12, 13)
                   for iv in (None, 16, ctx_at + 21)]
        # An encryption IV can overlap the input, and a decryption IV can
        # overlap the output. Keep the original memcpy's operands disjoint.
        layouts += [(src, ctx_at + i, None) for i in (0, 7, 66, 70, 1103, SIZE - 5)]
        layouts += [(ctx_at + 3, src, 8), (src, ctx_at + 8, ctx_at + 420),
                    (ctx_at - 7, ctx_at + 2, ctx_at + 1500),
                    (ctx_at + 25, src, src + 3 if decrypt else ctx_at + 29),
                    (src, ctx_at + 9, ctx_at + 11 if decrypt else src + 5)]
        for source, dest, iv in layouts:
            def blocks(lib, p):
                lib.av_blowfish_crypt(p(ctx_at), p(dest), p(source), 4, p(iv), decrypt)
                lib.av_blowfish_crypt(p(ctx_at), p(SIZE + 450), p(SIZE + 360), 1, p(iv), decrypt)
            run(blocks, initial)
            seen += 1
    print(f"zero-key vector and {seen} stock/Surface key, ECB, CBC and alias comparisons matched")


def compare_signatures(out, stock, build, cc):
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line)
    enabled = (build / "config.h").read_text() + (build / "config_components.h").read_text()
    for name in ("RTMPE_PROTOCOL", "LIBVIVE_BLOWFISH", "LIBVIVE_TEA"):
        if f"#define CONFIG_{name} 1\n" not in enabled:
            raise ValueError(f"RTMPE comparison needs CONFIG_{name} in {build}")
    components = ("avformat", "avcodec", "avutil")
    archives = [build / ("lib" + c) / ("lib" + c + ".a") for c in components]
    deps = [flag for c in components for flag in shlex.split(config["EXTRALIBS-" + c])]
    discard = "-Wl,-dead_strip" if sys.platform == "darwin" else "-Wl,--gc-sections"
    results = []
    for mode in ("stock", "checked"):
        control = [stock / "libavutil" / (c + ".o") for c in ("blowfish", "xtea")] if mode == "stock" else []
        exe = out / (mode + "-rtmpe")
        subprocess.run([cc, "-O2", "-D_ISOC11_SOURCE", "-I", build, "-I", config["SRC_PATH"],
                        HERE / "signatures.c", *control, discard, *archives,
                        *shlex.split(config["LDFLAGS"]), *deps, "-o", exe], cwd=build, check=True)
        results.append(subprocess.check_output([exe]))
    payload = results[0]
    assert len(payload) == 65536 and payload[:32768] != payload[32768:] and results[1] == payload
    print("1,024 type-8 and 1,024 type-9 registered RTMPE signatures matched")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--build", type=Path, required=True, help="configured stock static FFmpeg build")
    parser.add_argument("--core", type=Path, default=PORT.parents[1] / "core")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--local-exports", action="store_true")
    parser.add_argument("--rtmpe-build", type=Path,
                        help="configured RTMPE build with checked TEA/XTEA and Blowfish")
    a = parser.parse_args()
    src, build = a.source.resolve(), a.build.resolve()
    with tempfile.TemporaryDirectory() as directory:
        out = Path(directory)
        unit = Path("libavutil/blowfish.c")
        (out / unit.parent).mkdir()
        shutil.copyfile(src / unit, out / unit)
        subprocess.run(["git", "apply", "--exclude=configure", HERE / "ffmpeg.patch"], cwd=out, check=True)
        archive = library(out, a.core / ".lake/build/bin/nativeC", a.cc, a.core / "runtime",
                          local_exports=a.local_exports)
        config = (build / "ffbuild/config.mak").read_text().splitlines()
        libs = shlex.split(next(line.partition("=")[2] for line in config
                                if line.startswith("EXTRALIBS-avutil=")))
        stock = build / "libavutil/libavutil.a"
        flags = [a.cc, "-O2", "-std=c11", *(f"-I{x}" for x in (out, build, src, src / "libavutil"))]
        checked = out / "blowfish.o"
        subprocess.run([*flags, "-fPIC", "-DCONFIG_LIBVIVE_BLOWFISH=1", "-c", out / unit,
                        "-o", checked], check=True)
        handles = []
        for name, objs in (("stock", [build / unit.with_suffix(".o")]), ("checked", [checked, archive])):
            so = out / (name + ".so")
            subprocess.run([a.cc, "-shared", *objs, stock, *libs, "-o", so], check=True)
            handles.append(load(so))
            driver = out / (name + "-vectors")
            subprocess.run([*flags, src / "libavutil/tests/blowfish.c", *objs, stock, *libs,
                            "-o", driver], check=True)
            subprocess.run([driver], check=True)
        compare(*handles)
        if a.rtmpe_build:
            compare_signatures(out, build, a.rtmpe_build.resolve(), a.cc)


if __name__ == "__main__":
    main()
