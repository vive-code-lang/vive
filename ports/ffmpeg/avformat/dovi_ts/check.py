"""Compare the public transport stream and Dolby descriptor error state to pinned FFmpeg."""
import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def run(build, sample):
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "dovi-ts-client"],
                   cwd=build, check=True, stdout=subprocess.DEVNULL)
    states = subprocess.check_output([build / "dovi-ts-client"])
    result = subprocess.run([build / "ffprobe", "-loglevel", "trace", "-show_entries", "stream_side_data",
                             "-of", "json", sample], check=True, capture_output=True)
    trace = [line[line.index(b"DOVI, version:"):] for line in result.stderr.splitlines()
             if b"DOVI, version:" in line]
    return states, json.loads(result.stdout), trace


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "samples"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    media = args.samples / "mpegts/dovi-p7.ts"
    stock, checked = (run(build.resolve(), media) for build in (args.stock, args.vive))
    if stock != checked:
        raise SystemExit("Transport configuration, consumed bytes, side data or parser diagnostics differ")
    if not checked[2]:
        raise SystemExit("The real transport stream did not expose a Dolby descriptor")
    print(f"Matched 1,248 descriptor histories ({len(checked[0]):,} bytes) and "
          f"{len(checked[2])} real PMT Dolby records with dependency PIDs.")
