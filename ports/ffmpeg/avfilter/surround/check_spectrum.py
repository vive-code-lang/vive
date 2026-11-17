"""Compare the six checked surround analyses and speaker spectra against the pinned FFmpeg C routines."""
import argparse
import ctypes as C
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"
U, S, P, F, I = C.c_uint64, C.c_size_t, C.c_void_p, C.c_float, C.c_int
FLOATS = dict(sinf=1, cosf=1, tanf=1, sqrtf=1, atan2f=2, hypotf=2, powf=2, fminf=2, fmaxf=2)


def build(source, stock, out, cc, compiler):
    out.mkdir(parents=True, exist_ok=True)
    darwin = sys.platform == "darwin"
    shared = ["-dynamiclib"] if darwin else ["-shared"]
    linker = ["-Wl,-dead_strip", "-Wl,-undefined,dynamic_lookup"] if darwin else ["-Wl,--gc-sections"]
    suffix = ".dylib" if darwin else ".so"
    ref, candidate = out / ("stock" + suffix), out / ("selected" + suffix)
    subprocess.run([cc, "-std=c17", "-O3", "-DHAVE_AV_CONFIG_H", "-DBUILDING_avfilter",
                    "-fno-math-errno", "-fno-signed-zeros", "-fvisibility=hidden", "-fPIC",
                    "-ffunction-sections", "-fdata-sections", "-I", stock, "-I", source, *shared,
                    *linker, HERE / "spectrum_oracle.c", stock / "libavutil/libavutil.a", "-lm",
                    "-o", ref], check=True)
    args = [arg for root in ("surround_analyze", "surround_synthesize") for arg in (root, "vive_" + root)]
    subprocess.run([compiler, "export-many", HERE / "spectrum.vive", out, *args,
                    "--trust-foreign-module", HERE / "geometry.vive"], check=True)
    header = out / "spectral_math.h"
    includes = "#include <stdbool.h>\n#include <stdint.h>\n"
    decl = ""
    funcs = '#include "spectral_math.h"\n#include "libavutil/intfloat.h"\n#include <math.h>\n'
    for op, arity in FLOATS.items():
        args = ["x", "y"][:arity]
        sig = "bool vsr_" + op + "(" + ", ".join("uint64_t " + x for x in args) + ", uint64_t *out)"
        decl += sig + ";\n"
        params = ", ".join("av_int2float(" + x + ")" for x in args)
        funcs += f"{sig} {{ *out = av_float2int({op}({params})); return true; }}\n"
    decl += "bool vsr_sincosf(uint64_t, uint64_t *, uint64_t *);\n"
    funcs += ("bool vsr_sincosf(uint64_t a, uint64_t *s, uint64_t *c) { "
              "float x=av_int2float(a); *s=av_float2int(sinf(x)); *c=av_float2int(cosf(x)); return true; }\n")
    header.write_text(includes + decl)
    math = out / "spectral_math.c"
    math.write_text(funcs)
    subprocess.run([cc, "-O3", "-ffp-contract=on", "-fno-math-errno", "-fPIC", *shared, "-I", CORE / "runtime",
                    "-I", source, "-include", header, out / "vive_surround_analyze.c",
                    out / "vive_surround_synthesize.c", math, "-lm", "-o", candidate], check=True)
    return C.CDLL(str(ref)), C.CDLL(str(candidate))


def word(value):
    return struct.unpack("=I", struct.pack("=f", value))[0]


def compare(oracle, selected):
    ref = oracle.sr_oracle
    ref.argtypes = [I, I, P, P, P, P, P, P, F, F, F, I, I, F, F]
    ref.restype = None
    analyze, synth = selected.vive_surround_analyze, selected.vive_surround_synthesize
    analyze.argtypes = [P, S] * 7 + [U] * 8
    synth.argtypes = [P, S] * 3 + [U] * 6
    analyze.restype = synth.restype = C.c_bool
    bins = 65
    rng = random.Random(23817)
    planes = [[rng.uniform(-3, 3) for _ in range(2 * bins)] for _ in range(6)]
    for ch, plane in enumerate(planes):
        plane[:10] = [0., 0., 5e-11 * (ch + 1), -2e-11, 0., (-1.) ** ch, -1., (-1.) ** ch * 1e-6, 1., 0.]
    # Keep the small opposite-phase inputs and finite angles above. These
    # bins also distinguish the payload chosen by the direct 7.1 projection.
    exceptional = (0, 1, 0x80000000, 0x80000001, 0x7f7fffff, 0xff7fffff,
                   0x7f800000, 0xff800000, 0x7fc0000a, 0xffc00111, 0x40000000)
    exceptional = [struct.unpack("=f", struct.pack("=I", value))[0] for value in exceptional]
    for channel, plane in enumerate(planes):
        for n in range(6, 44):
            if n == 23:
                continue
            plane[2*n] = exceptional[(n + 3 * channel) % len(exceptional)]
            plane[2*n+1] = exceptional[(2*n + channel) % len(exceptional)]
    left = (F * 9)(0.5, .9, 1.3, .7, .4, 1.2, .93, .65, 1.6)
    top = (F * 9)(1.16, .83, .6, 1.15, .91, 1.4, .38, 1.3, .7)
    raw = (F * (12 * bins))(*(v for plane in planes for v in plane))
    history = [rng.uniform(.05, .75) for _ in range(9 * bins)]
    scenes = speakers = 0
    for mode, count in enumerate((2, 3, 3, 5, 6, 6)):
        for angle, focus, smooth, lfe, subtract in ((90., 0., 0., 1, 0), (46.25, -.7, .32, 1, 1), (137., .43, .8, 0, 1)):
            expected = (F * (18 * bins))()
            original_history = (F * (9 * bins))(*history)
            original_scene = (F * (16 * bins))()
            ref(mode, bins, raw, expected, original_history, original_scene, left, top,
                smooth, angle, focus, lfe, subtract, 3.5, 17.25)
            for big in (0, 1):
                order = ">" if big else "<"
                def packed(xs):
                    return struct.pack(order + str(len(xs)) + "f", *xs)
                views = [packed(planes[c]) if c < count else b"" for c in range(6)]
                args = [arg for data in views for arg in (data, len(data))]
                scene = C.create_string_buffer(64 * bins)
                if not analyze(*args, scene, len(scene), mode, lfe, subtract, word(3.5), word(17.25),
                               word(angle), word(focus), big):
                    raise ValueError(f"analysis refused mode {mode}")
                if mode < 3:
                    for n in range(bins):
                        want = packed(original_scene[16*n:16*n+9])
                        if scene.raw[64*n:64*n+36] != want:
                            got = struct.unpack_from(order + "9I", scene.raw, 64*n)
                            wanted = struct.unpack(order + "9I", want)
                            raise ValueError(f"scene {mode=} {n=} {angle=} {focus=}: "
                                             f"{[(i, hex(a), hex(b)) for i,(a,b) in enumerate(zip(got,wanted)) if a!=b]}")
                scenes += 1
                for role in range(9):
                    if mode >= 3 and role == 6:
                        continue
                    out = C.create_string_buffer(8 * bins)
                    start, end = role * bins, (role + 1) * bins
                    state = C.create_string_buffer(packed(history[start:end]), 4 * bins)
                    if not synth(scene, len(scene), out, len(out), state, len(state), mode, role,
                                 word(left[role]), word(top[role]), word(smooth), big):
                        raise ValueError(f"synthesis refused {mode=} {role=}")
                    for what, got, values in (("output", out.raw, expected[2*start:2*end]),
                                              ("history", state.raw, original_history[start:end])):
                        want = packed(values)
                        if got != want:
                            i = next(i for i,(a,b) in enumerate(zip(got,want)) if a!=b)//4
                            x = struct.unpack_from(order+"I",got,4*i)[0]
                            y = struct.unpack_from(order+"I",want,4*i)[0]
                            raise ValueError(f"{what} {mode=} {role=} {angle=} {focus=} {smooth=} word {i}: {x:#x} != {y:#x}")
                    speakers += 1
    print(f"{scenes} analyzed scenes and {speakers} speaker spectra/history planes match stock in both byte orders")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("stock", type=Path)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--cc", default="clang")
    p.add_argument("--compiler", type=Path, default=CORE / ".lake/build/bin/nativeC")
    a = p.parse_args()
    compare(*build(a.source, a.stock, a.out.resolve(), a.cc, a.compiler))
