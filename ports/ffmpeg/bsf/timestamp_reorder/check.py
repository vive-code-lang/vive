"""Compare registered stock and checked dts2pts with the same public AVBSF client."""
import argparse
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from avc_fields import write_fixture


def observe(build, out):
    out.mkdir(exist_ok=True, parents=True)
    config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                  if "=" in line and not line.startswith("#"))
    client = out / "client"
    flags = [word for key in ("LDFLAGS", "EXTRALIBS-avcodec", "EXTRALIBS-avutil")
             for word in shlex.split(config[key])]
    subprocess.run([*shlex.split(config["CC"]), "-O2", "-UNDEBUG", "-I.", "-Isrc", HERE / "client.c",
                    "-o", client, "libavcodec/libavcodec.a", "libavutil/libavutil.a", *flags],
                   check=True, cwd=build)
    syntax = []
    for kind, fields in ((1, False), (1, True), (2, False)):
        path = out / f"poc{kind}-fields{int(fields)}.packets"
        write_fixture(path, kind, fields)
        syntax.append(path)
    with (out / "trace").open("wb") as trace, (out / "errors").open("wb") as errors:
        subprocess.run([client, HERE / "x264.packets", HERE / "x265.packets", out / "payload", *syntax],
                       check=True, stdout=trace, stderr=errors)
    return (out / "trace").read_text().splitlines()[-1]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "vive", "work"):
        parser.add_argument("--" + arg, required=True, type=Path)
    args = parser.parse_args()
    work = args.work.resolve()
    results = [observe(build.resolve(), work / name) for name, build in
               (("stock", args.stock), ("vive", args.vive))]
    for name in ("trace", "payload", "errors"):
        if (work / "stock" / name).read_bytes() != (work / "vive" / name).read_bytes():
            raise SystemExit(f"{name} differs under {work}")
    print(results[0])
    print(f"All packet traces and {(work / 'stock/payload').stat().st_size:,} payload bytes match")
