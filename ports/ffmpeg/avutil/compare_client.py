"""Compare a public libavutil client linked to the stock and Surface FFmpeg builds."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link


def transcript(source, build, executable, arguments=()):
    argv = client_link(build)
    argv[argv.index("-o") + 1] = executable
    argv[1:1] = ["-std=c11", "-I.", "-Isrc", str(source)]
    subprocess.run(argv, cwd=build, check=True)
    return subprocess.check_output([executable, *arguments])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client", type=Path)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--argument", action="append", default=[], help="argument passed to both clients")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    expected = transcript(args.client.resolve(), args.stock.resolve(), work / "check-stock", args.argument)
    got = transcript(args.client.resolve(), args.vive.resolve(), work / "check-vive", args.argument)
    if got != expected:
        raise SystemExit("stock and Surface public API transcripts differ")
    print(f"Matched {len(got)} bytes from {args.client.name}.")
