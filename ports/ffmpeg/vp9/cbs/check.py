"""Compare the public VP9 CBS reader, writer and field traces on actual packets."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import subprocess

TRACE = re.compile(rb"\[trace_headers @ [^\]]+\] (.*)")


def observe(binary, sample):
    command = [binary, "-nostdin", "-nostats", "-hide_banner", "-loglevel", "info", "-i", sample,
               "-map", "0:v:0", "-c:v", "copy", "-copyinkf", "-bsf:v", "vp9_metadata=color_space=bt709,trace_headers",
               "-f", "ivf", "pipe:1"]
    result = subprocess.run(command, capture_output=True, check=True)
    return result.stdout, TRACE.findall(result.stderr)


def compare(pair):
    stock, candidate, sample = pair
    original, actual = observe(stock, sample), observe(candidate, sample)
    if not original[1]:
        raise ValueError(f"{sample.name} generated no CBS traces")
    if original[0] != actual[0]:
        raise ValueError(f"{sample.name} rewrote different VP9 packet bytes")
    if original[1] != actual[1]:
        raise ValueError(f"{sample.name} changed the CBS field trace")
    return len(original[0]), len(original[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--samples", type=Path, required=True, help="FFmpeg FATE sample root")
    parser.add_argument("vectors", nargs="*")
    args = parser.parse_args()
    directory = args.samples / "vp9-test-vectors"
    vectors = [directory / name for name in args.vectors] if args.vectors else sorted(
        path for path in directory.iterdir() if path.suffix in (".ivf", ".webm"))
    if not vectors:
        parser.error(f"no VP9 vectors in {directory}")
    with ThreadPoolExecutor() as workers:
        counts = list(workers.map(compare, ((args.stock, args.vive, path) for path in vectors)))
    print(f"{len(counts)} VP9 metadata rewrites, {sum(n for n, _ in counts):,} IVF bytes, "
          f"{sum(n for _, n in counts):,} matching CBS trace lines")


if __name__ == "__main__":
    main()
