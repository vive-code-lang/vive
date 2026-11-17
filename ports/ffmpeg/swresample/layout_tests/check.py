"""Compare scalar and SIMD FIR results, clock advancement, rounding modes and flags."""
import argparse
from pathlib import Path
import shlex
import subprocess


HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"


def check(build, out, native, cc):
    out.mkdir(parents=True, exist_ok=True)
    generated = out / "float_layouts.c"
    with generated.open("w") as stream:
        subprocess.run([native, "export", HERE.parent / "float_layouts.vive",
                        "swr_vector_dot", "vive_swr_vector_dot",
                        "--trust-foreign-module", HERE.parent / "ambient.vive"], stdout=stream, check=True)
    binary = out / "layout_oracle"
    dispatch = out / "dispatch.c"
    with dispatch.open("w") as stream:
        subprocess.run([native, "export", HERE.parent / "dispatch.vive", "swr_fir_layout",
                        "vive_swr_fir_layout"], stdout=stream, check=True)
    libraries = []
    for line in (build / "ffbuild/config.mak").read_text().splitlines():
        name, _, flags = line.partition("=")
        if name in ("EXTRALIBS-swresample", "EXTRALIBS-avutil"):
            libraries.extend(shlex.split(flags))
    subprocess.run([cc, "-std=c11", "-O2", "-I", build, "-I", build / "src",
                    "-I", HERE.parent, "-I", CORE / "runtime", HERE / "oracle.c", generated, dispatch,
                    build / "libswresample/libswresample.a", build / "libavutil/libavutil.a",
                    *libraries, "-o", binary], check=True)
    subprocess.run([binary], check=True)

    plane = out / "plane.c"
    with plane.open("w") as stream:
        subprocess.run([native, "export", HERE.parent / "float.vive", "swr_fir_float",
                        "vive_swr_fir_float", "--trust-foreign-module", HERE.parent / "ambient.vive",
                        "--trust-foreign-module", HERE.parent / "planes.vive"], stdout=stream, check=True)
    obj = plane.with_suffix(".o")
    subprocess.run([cc, "-O3", "-std=c11", "-fno-math-errno", "-fno-signed-zeros",
                    "-I", CORE / "runtime", "-c", plane, "-o", obj], check=True)
    scalar = out / "scalar_oracle"
    subprocess.run([cc, "-std=c11", "-O2", "-I", build, "-I", build / "src",
                    "-I", HERE.parent, HERE / "scalar.c", obj,
                    build / "libswresample/libswresample.a", build / "libavutil/libavutil.a",
                    *libraries, "-o", scalar], check=True)
    subprocess.run([scalar], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock_build", type=Path, help="configured and built pinned FFmpeg")
    parser.add_argument("out", type=Path)
    parser.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    check(args.stock_build, args.out, args.native, args.cc)
