"""Compare public MD5 calls, resumable context bytes and aliases against pinned FFmpeg."""
import argparse
import ctypes as C
import hashlib
from pathlib import Path
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path.insert(0, str(PORT))
from upstream.packages.md5 import library


def load(path):
    dll = C.CDLL(str(path))
    ptr = C.c_void_p
    for name, args in {"init": [ptr], "update": [ptr, ptr, C.c_size_t], "final": [ptr, ptr],
                       "sum": [ptr, ptr, C.c_size_t]}.items():
        fn = getattr(dll, "av_md5_" + name)
        fn.argtypes, fn.restype = args, None
    return dll


def compare(stock, checked):
    sizes = [C.c_int.in_dll(lib, "av_md5_size").value for lib in (stock, checked)]
    assert sizes == [88, 88], sizes
    payload = bytes((i * 131 + i // 7) & 255 for i in range(8193))
    cases = 0
    for length in [*range(134), 255, 256, 1579, len(payload)]:
        wanted = hashlib.md5(payload[:length]).digest()
        for chunk in (1, 13, 55, 63, 64, 65, 129, 1024):
            states = [C.create_string_buffer(b"\xa5" * 88, 88) for _ in range(2)]
            for lib, state in zip((stock, checked), states):
                lib.av_md5_init(state)
            assert states[0].raw == states[1].raw
            for start in range(0, length, chunk):
                piece = payload[start:min(length, start + chunk)]
                for lib, state in zip((stock, checked), states):
                    lib.av_md5_update(state, piece, len(piece))
                assert states[0].raw == states[1].raw, (length, chunk, start)
            digests = []
            for lib, state in zip((stock, checked), states):
                lib.av_md5_update(state, None, 0)
                out = C.create_string_buffer(16)
                lib.av_md5_final(state, out)
                digests.append(out.raw)
            assert digests == [wanted, wanted] and states[0].raw == states[1].raw
            cases += 1
    # The complete source is consumed before the one-shot call publishes its digest.
    for offset in range(33):
        results = []
        for lib in (stock, checked):
            data = C.create_string_buffer(payload[:128])
            lib.av_md5_sum(C.byref(data, offset), data, 128)
            results.append(data.raw)
        assert results[0] == results[1] and results[0][offset:offset + 16] == hashlib.md5(payload[:128]).digest()
    # Defined overlaps exercise delayed reads of the count and chaining words;
    # none of the stock memcpy calls have overlapping source and destination.
    for offset, size in ((0, 192), (64, 192), (128, 8), (196, 64), (200, 16)):
        results = []
        for lib in (stock, checked):
            data = C.create_string_buffer(payload[:400])
            state = C.byref(data, 128)
            lib.av_md5_init(state)
            lib.av_md5_update(state, C.byref(data, offset), size)
            results.append(data.raw)
        assert results[0] == results[1], (offset, size)
    # The caller can place the digest inside its context; libavutil writes a
    # complete little-endian word before reading the following native word.
    for offset in range(114, 217):
        results = []
        for lib in (stock, checked):
            data = C.create_string_buffer(payload[:400])
            state = C.byref(data, 128)
            lib.av_md5_init(state)
            lib.av_md5_update(state, payload, 199)
            lib.av_md5_final(state, C.byref(data, offset))
            results.append(data.raw)
        assert results[0] == results[1], offset
    unaligned = C.create_string_buffer(payload)
    for off in (1, 2, 3):
        for head in (0, 1, 63):
            for length in (62, 64, 65, 127, 128, 141):
                states = [C.create_string_buffer(b"\xa5" * 88, 88) for _ in range(2)]
                for lib, state in zip((stock, checked), states):
                    lib.av_md5_init(state)
                    lib.av_md5_update(state, payload, head)
                    lib.av_md5_update(state, C.byref(unaligned, off), length)
                assert states[0].raw == states[1].raw, (off, head, length)
    print(f"{cases} streaming histories, 141 aliases and 54 unaligned continuations matched")


def other_endian(stock, checked):
    """Exercise the opposite state serialization on the current CPU."""
    ptr, size, word = C.c_void_p, C.c_size_t, C.c_uint64
    calls = {
        "init": [ptr, size, word],
        "update": [ptr, size, ptr, size, word, word],
        "finish": [ptr, size, word],
        "digest": [ptr, size, ptr, size, ptr, size, word, word, word],
    }
    for name, args in calls.items():
        fn = getattr(checked, "vive_av_md5_" + name)
        fn.argtypes, fn.restype = args, C.c_bool
    big = int(sys.byteorder == "little")
    raw = bytes((i * 31 + 9) % 256 for i in range(517))
    a, b = (C.create_string_buffer(b"\xa5" * 88, 88) for _ in range(2))
    stock.av_md5_init(a)
    assert checked.vive_av_md5_init(b, 88, big)
    for start in range(0, len(raw), 37):
        chunk = raw[start:start + 37]
        stock.av_md5_update(a, chunk, len(chunk))
        assert checked.vive_av_md5_update(b, 88, chunk, len(chunk), big, 4)
        reverse_words = b"".join(a.raw[i:i+4][::-1] for i in range(72, 88, 4))
        assert b.raw == a.raw[:8][::-1] + a.raw[8:72] + reverse_words
    digest = C.create_string_buffer(16)
    assert checked.vive_av_md5_finish(b, 88, big)
    assert checked.vive_av_md5_digest(C.byref(b, 72), 16, digest, 16, None, 0, 0, 0, big)
    assert digest.raw == hashlib.md5(raw).digest()


def build_probes(stock, native, cc, work, force_staged):
    src = (stock / "src").resolve()
    runtime = PORT.parents[1] / "core/runtime"
    link = work / "link"
    link.mkdir()
    archive = library(link, native, cc, runtime)
    relative = Path("libavutil/md5.c")
    (work / relative).parent.mkdir()
    shutil.copyfile(src / relative, work / relative)
    subprocess.run(["git", "apply", "--include=libavutil/md5.c", HERE / "ffmpeg.patch"], cwd=work, check=True)
    config = dict(line.split("=", 1) for line in (stock / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    libs = [stock / "libavutil/libavutil.a", *shlex.split(config["EXTRALIBS-avutil"])]
    includes = []
    if force_staged:
        # Run libavutil's portable staging implementation on this host.
        config_text = (stock / "config.h").read_text()
        (work / "config.h").write_text(config_text.replace("#define HAVE_FAST_UNALIGNED 1",
                                                           "#define HAVE_FAST_UNALIGNED 0"))
        includes = ["-I", work]
    results = []
    for mode, source, options in (("stock", src / relative, []),
                                  ("checked", work / relative, ["-DCONFIG_LIBVIVE_MD5=1", archive])):
        output = work / (mode + ".so")
        subprocess.run([cc, "-std=c11", "-O2", "-fPIC", "-shared", "-DHAVE_AV_CONFIG_H",
                        "-include", "config.h", *includes, "-I", stock, "-I", src,
                        "-I", src / "libavutil", "-I", link, source, *options, *libs, "-o", output], check=True)
        results.append(load(output))
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="configured, built FFmpeg 8.1.1 stock directory")
    parser.add_argument("--native", type=Path, default=PORT.parents[1] / "core/.lake/build/bin/nativeC")
    parser.add_argument("--cc", default="cc")
    parser.add_argument("--staged-unaligned", action="store_true",
                        help="also compare the portable unaligned-block staging path on this host")
    args = parser.parse_args()
    for force_staged in ((False, True) if args.staged_unaligned else (False,)):
        with tempfile.TemporaryDirectory() as tmp:
            libs = build_probes(args.stock.resolve(), args.native.resolve(), args.cc, Path(tmp), force_staged)
            compare(*libs)
            if not force_staged:
                other_endian(*libs)
