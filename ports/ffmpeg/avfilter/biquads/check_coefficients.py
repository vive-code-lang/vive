"""Compare initial, normalized and converted taps in two registered FFmpeg builds."""
import argparse
import itertools
from pathlib import Path
import shlex
import struct
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
RECORD = struct.Struct("=12Q6I")
# One-pole phase, paired shelf coefficients, singular transforms and narrowing
# depend on expression order when the host changes rounding or flushes inputs.
CASES = (
    ("bass", 48000, "frequency=931:poles=1:width_type=q:width=0.70710678:gain=-5.25"),
    ("lowshelf", 44100, "frequency=14713:poles=2:width_type=q:width=1.1:gain=7.234567"),
    ("highshelf", 8000, "frequency=16:poles=2:width_type=s:width=0.32223:gain=13.125"),
    ("tiltshelf", 96000, "frequency=997:width_type=q:width=0.031:gain=-28.4"),
    ("equalizer", 22050, "frequency=2629.120032835635:width_type=s:width=1.4087565423329722:gain=-65.8657971570718"),
    ("allpass", 44100, "frequency=33:order=1:width_type=q:width=2"),
    ("bandpass", 48000, "frequency=1000:width_type=q:width=5e-324:csg=1"),
    ("biquad", 48000, "a0=1.21:a1=-0.87654321:a2=0.1161:b0=0.435671:b1=-0.09764123:b2=0.1141701"),
)


def build_probe(src, build, output):
    # Initialize filters through AVOptions. Only tap readback needs the layout
    # of BiquadsContext, which comes from the source that built this library.
    source = (src / "libavfilter/af_biquads.c").read_text()
    start = source.index("enum FilterType")
    end = source.index("} BiquadsContext;", start) + len("} BiquadsContext;")
    (output.parent / "biquad_test_context.h").write_text(source[start:end] + "\n")
    opts = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines() if "=" in line)
    deps = ("avfilter", "avformat", "avcodec", "swscale", "swresample", "avutil")
    archives = [build / ("lib" + dep) / ("lib" + dep + ".a") for dep in deps]
    extras = [arg for dep in deps for arg in shlex.split(opts.get("EXTRALIBS-" + dep, ""))]
    subprocess.run([*shlex.split(opts["CC"]), *shlex.split(opts["CFLAGS"]), "-include", build / "config.h", "-I" + str(output.parent),
                    "-I" + str(build), "-I" + str(src), HERE / "coefficient_probe.c",
                    *shlex.split(opts.get("LDFLAGS", "")), *archives, *extras, "-o", output], check=True)


def cases(full):
    default_modes = {"bass": "di", "lowshelf": "di", "highshelf": "di", "tiltshelf": "zdf",
                     "equalizer": "svf", "allpass": "latt", "bandpass": "latt", "biquad": "latt"}
    for name, rate, options in CASES:
        modes = ("di", "latt", "svf", "zdf") if full else (default_modes[name],)
        for mode, direction, flush in itertools.product(modes, range(4), range(2)):
            for norm in ((0, 1) if full else (int(mode == "svf"),)):
                yield f"{direction} {flush} {rate} {name} {options}:normalize={norm}:transform={mode}:precision=f64"


def compare(stock, selected, tests):
    data = ("\n".join(tests) + "\n").encode()
    a, b = (subprocess.run([exe], input=data, stdout=subprocess.PIPE, check=True).stdout
            for exe in (stock, selected))
    if len(a) != len(tests) * RECORD.size or len(b) != len(a):
        raise ValueError("missing coefficient records")
    names = [f"{stage}.{axis}{i}" for stage in ("initial", "double", "float") for axis in "ab" for i in range(3)]
    for case, left, right in zip(tests, RECORD.iter_unpack(a), RECORD.iter_unpack(b)):
        if left != right:
            diff = ", ".join(f"{n}={x:#x}/{y:#x}" for n, x, y in zip(names, left, right) if x != y)
            raise ValueError(f"{case}: {diff}")
    print(f"{len(tests)} registered graphs matched all 18 coefficient bit patterns")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock_source", "stock_build", "candidate_source", "candidate_build"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--full", action="store_true", help="exercise all coefficient bases with normalization on and off")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        exes = directory / "stock", directory / "candidate"
        build_probe(args.stock_source.resolve(), args.stock_build.resolve(), exes[0])
        build_probe(args.candidate_source.resolve(), args.candidate_build.resolve(), exes[1])
        compare(*exes, list(cases(args.full)))
