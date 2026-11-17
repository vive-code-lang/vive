"""Compare public VP9 BSF packets, native errors and buffer lifetimes with stock."""
import argparse
import filecmp
from pathlib import Path
import shlex
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def observe(build, directory):
    directory.mkdir(parents=True, exist_ok=True)
    client = directory / "client"
    if (build / "ffprobe").exists():
        command = client_link(build)
        command[command.index("ffprobe_g")] = str(client)
    else:
        # A reduced avcodec-only build needs just the platform flags FFmpeg selected.
        config = dict(line.split("=", 1) for line in (build / "ffbuild/config.mak").read_text().splitlines()
                      if "=" in line and not line.startswith("#"))
        command = [config["CC"], "-o", str(client), "libavcodec/libavcodec.a", "libavutil/libavutil.a"]
        for flags in ("LDFLAGS", "EXTRALIBS-avcodec", "EXTRALIBS-avutil"):
            command.extend(shlex.split(config[flags]))
    command[1:1] = ["-O2", "-UNDEBUG", "-I.", "-Isrc", str(HERE / "client.c")]
    subprocess.run(command, cwd=build, check=True)
    with (directory / "trace").open("wb") as trace:
        subprocess.run([client, directory / "packets"], stdout=trace, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("stock", "vive", "work"):
        parser.add_argument("--" + arg, required=True, type=Path)
    args = parser.parse_args()
    stock, vive = [args.work.resolve() / name for name in ("stock", "vive")]
    observe(args.stock.resolve(), stock)
    observe(args.vive.resolve(), vive)
    for item in ("trace", "packets"):
        if not filecmp.cmp(stock / item, vive / item, shallow=False):
            raise SystemExit(f"{item} differs: {stock / item} and {vive / item}")
    print((stock / "trace").read_text().splitlines()[-1])
    print(f"{(stock / 'packets').stat().st_size:,} payload bytes and all packet traces match")
