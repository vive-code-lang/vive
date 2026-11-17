"""Qualify the shared MSB-first Golomb readers with a configured stock FFmpeg tree."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[3] / "core"


def check(build, native, cc, work):
    probe = work / "probe.c"
    with probe.open("wb") as output:
        subprocess.run([native, "export", HERE / "golomb_probe.vive", "h26x_golomb_probe",
                        "vive_h26x_golomb_probe"], stdout=output, check=True)
    obj = work / "probe.o"
    subprocess.run([cc, "-std=c17", "-O2", "-I", CORE / "runtime", "-c", probe, "-o", obj],
                   check=True)
    for unchecked in (0, 1):
        exe = work / f"golomb-{unchecked}"
        subprocess.run([cc, "-std=c17", "-O2", "-DHAVE_AV_CONFIG_H",
                        f"-DUNCHECKED_BITSTREAM_READER={unchecked}", "-I", build,
                        "-I", build / "src", HERE / "golomb_check.c", obj,
                        build / "libavcodec/libavcodec.a", build / "libavutil/libavutil.a",
                        "-pthread", "-lm", "-o", exe], check=True)
        subprocess.run([exe], check=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("--native", type=Path, default=CORE / ".lake/build/bin/nativeC")
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        check(args.stock.resolve(), args.native, args.cc, Path(tmp))
