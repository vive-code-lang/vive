"""Compare all packed and planar conversion pairs against a configured stock FFmpeg."""
import argparse
import ctypes
import itertools
import json
import platform
import shlex
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swresample.convert.build import install

CORE = HERE.parents[3] / "core"


def libraries(source, stock, out, native, cc, candidate_object=None, archive=None):
    patched = out / "patched"
    if candidate_object:
        candidate = [candidate_object, archive]
    else:
        (patched / "libswresample").mkdir(parents=True, exist_ok=True)
        for name in ("audioconvert.c", "audioconvert.h"):
            (patched / "libswresample" / name).write_bytes((source / "libswresample" / name).read_bytes())
        subprocess.run(["git", "apply", HERE / "ffmpeg.patch"], cwd=patched, check=True)
        objects = install(out / "generated", native, CORE / "runtime", cc)
        candidate = [patched / "libswresample/audioconvert.c", *objects]
    native_libs = [stock / "libswresample/libswresample.a", stock / "libavutil/libavutil.a"]
    flags = [cc, "-O2", "-std=c17", "-shared", "-fPIC", "-I", stock, "-I", source,
             "-I", source / "libswresample", "-I", HERE.parent]
    system = []
    for line in (stock / "ffbuild/config.mak").read_text().splitlines():
        if line.startswith(("EXTRALIBS-swresample=", "EXTRALIBS-avutil=")):
            system += shlex.split(line.split("=", 1)[1])
    for name in ("stock", "surface"):
        sources = [HERE / "fixture.c"]
        if name == "surface":
            sources += candidate
        path = out / (name + ".so")
        args = ["-DCONFIG_LIBVIVE_SWR=1", "-I", patched] if name == "surface" else []
        subprocess.run([*flags[:5], *args, *flags[5:], *sources, *native_libs, *system, "-o", path], check=True)
        fn = ctypes.CDLL(str(path)).swr_format_fixture
        fn.argtypes = [ctypes.c_int] * 7 + [ctypes.c_void_p, ctypes.POINTER(ctypes.c_int), ctypes.POINTER(ctypes.c_int)]
        fn.restype = ctypes.c_int
        yield fn


def compare(pair, case):
    values = []
    for fn in pair:
        dest, flags = ctypes.create_string_buffer(8 * (35 * 8 + 64)), ctypes.c_int()
        status = ctypes.c_int()
        n = fn(*case, dest, ctypes.byref(flags), ctypes.byref(status))
        values.append((status.value, flags.value, dest.raw[:max(n, 0)]))
    return values


def check_byte_order(path):
    """Reverse complete sample words across both byte-order forms of the same checked root."""
    fn = ctypes.CDLL(str(path)).vive_swr_convert_plane
    fn.argtypes = [ctypes.c_void_p, ctypes.c_size_t] * 3 + [ctypes.c_uint64] * 10
    fn.restype = ctypes.c_bool
    widths = {0: 1, 1: 2, 2: 4, 3: 4, 4: 8, 10: 8}
    failures = []
    for (source, iw), (dest, ow) in itertools.product(widths.items(), repeat=2):
        numbers = [0, 1, (1 << (8 * iw - 1)) - 1, 1 << (8 * iw - 1), (1 << (8 * iw)) - 1]
        numbers += [(0x9e3779b97f4a7c15 * i) % (1 << (8 * iw)) for i in range(1, 24)]
        outputs = []
        for big, order in enumerate(("little", "big")):
            src = b"".join(value.to_bytes(iw, order) for value in numbers)
            output = ctypes.create_string_buffer(ow * len(numbers))
            ok = fn(src, len(src), None, 0, output, len(output), source, dest, len(numbers),
                    iw, ow, 0, 0, big, 0, 0)
            values = [int.from_bytes(output.raw[i:i+ow], order) for i in range(0, len(output), ow)]
            outputs.append((ok, values))
        if not outputs[0][0] or outputs[0] != outputs[1]:
            failures.append((source, dest))
    return failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True, help="Pristine FFmpeg 8.1.1 source")
    parser.add_argument("--stock", type=Path, required=True, help="Its configured build with libswresample and libavutil")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="clang")
    parser.add_argument("--candidate-object", type=Path, help="Use FFbuild's actual patched audioconvert.o")
    parser.add_argument("--provider-archive", type=Path, help="Checked archive linked by that configured build")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    if bool(args.candidate_object) != bool(args.provider_archive):
        parser.error("--candidate-object and --provider-archive describe a linked pair")
    pair = list(libraries(args.source.resolve(), args.stock.resolve(), args.out.resolve(), args.native.resolve(),
                          args.cc, args.candidate_object, args.provider_archive))
    totals = {"direct": 0, "public": 0, "in_place": 0}
    first = []
    data_failures = flag_failures = 0
    # Every format pair and both layout directions reach the public streaming API.
    # Direct calls vary vector prefix, scalar tail, map, alignment and rounding.
    public = itertools.product(range(12), range(12), [2], [17], [4], [0, 1], [0])
    direct = itertools.product(range(12), range(12), [1, 2, 6, 8], [0, 1, 15, 16, 17, 35],
                               [0, 1, 2], [0, 1], range(4))
    # These shared-storage cases cover scalar aliases and NEON's actual register
    # schedule when storing one packed output across several input planes.
    formats = (0, 1, 2, 3, 4, 10)
    alias_pairs = list(itertools.product(formats, formats)) + [(8, 1), (8, 2), (3, 6), (3, 7)]
    aliased = ((i, o, ch, n, mode, cpu, 0) for (i, o), ch, n, mode, cpu in
               itertools.product(alias_pairs, [1, 2, 3, 4, 5, 6, 7, 8], [16, 17, 35], [8, 12], [0, 1]))
    for case in itertools.chain(public, direct, aliased):
        a, b = compare(pair, case)
        totals["in_place" if case[4] & 8 else "public" if case[4] & 4 else "direct"] += 1
        data_ok = a[0] == b[0] and a[2] == b[2]
        flags_ok = a[1] == b[1]
        data_failures += not data_ok
        flag_failures += not flags_ok
        if not (data_ok and flags_ok) and len(first) < 12:
            index = next((i for i,(x,y) in enumerate(zip(a[2], b[2])) if x != y), None)
            first.append({"case": case, "status": [a[0], b[0]], "fenv": [a[1], b[1]],
                          "first_difference": index,
                          "values": [v[2][index:index+8].hex() for v in (a,b)] if index is not None else []})
    byte_order_failures = check_byte_order(args.out / "surface.so")
    stock_api = ctypes.CDLL(str(args.out / "stock.so"))
    stock_api.av_force_cpu_flags(-1)
    summary = {"arch": platform.machine(), "ffmpeg_cpu_flags": hex(stock_api.av_get_cpu_flags()),
               **totals, "byte_order_pairs": 36, "data_failures": data_failures,
               "fenv_failures": flag_failures, "byte_order_failures": byte_order_failures, "examples": first}
    print(json.dumps(summary, indent=2))
    (args.out / "result.json").write_text(json.dumps(summary, indent=2) + "\n")
    return int(bool(data_failures or flag_failures or byte_order_failures))


if __name__ == "__main__":
    sys.exit(main())
