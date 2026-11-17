"""Compare decoded VP9 pixels from the pinned test-vector directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess


def compare(stock, vive, sample, decoder_options):
    args = ["-nostdin", "-v", "error", *decoder_options, "-i", sample, "-map", "0:v:0",
            "-an", "-sn", "-fps_mode", "passthrough", "-threads", "1", "-c:v", "rawvideo",
            "-f", "rawvideo", "-"]
    with subprocess.Popen([stock, *args], stdout=subprocess.PIPE) as a, \
         subprocess.Popen([vive, *args], stdout=subprocess.PIPE) as b:
        size = 0
        try:
            while True:
                reference = a.stdout.read(1 << 20)
                candidate = b.stdout.read(1 << 20)
                if candidate != reference:
                    raise ValueError(f"{sample.name} differs in the block starting at byte {size}")
                if not reference:
                    break
                size += len(reference)
            statuses = a.wait(), b.wait()
            if statuses != (0, 0) or not size:
                raise ValueError(f"{sample.name} returned {statuses} and decoded {size} bytes")
        finally:
            for process in (a, b):
                if process.poll() is None:
                    process.kill()
        return size


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", required=True, type=Path, help="stock ffmpeg executable")
    parser.add_argument("--vive", required=True, type=Path, help="checked ffmpeg executable")
    parser.add_argument("--samples", required=True, type=Path, help="FATE samples root")
    parser.add_argument("--decoder-threads", type=int, default=1, help="decoder threads per input")
    parser.add_argument("--thread-type", choices=("frame", "slice"), help="select frame or slice threading")
    parser.add_argument("vectors", nargs="*", help="specific .webm or .ivf files in vp9-test-vectors")
    args = parser.parse_args()
    directory = args.samples / "vp9-test-vectors"
    files = ([directory / name for name in args.vectors] if args.vectors else
             sorted(p for p in directory.iterdir() if p.suffix in (".ivf", ".webm")))
    if not files:
        parser.error(f"no VP9 vectors found in {directory}")
    decoder_options = ["-threads", str(args.decoder_threads)]
    if args.thread_type:
        decoder_options.extend(("-thread_type", args.thread_type))
    with ThreadPoolExecutor() as workers:
        sizes = workers.map(lambda p: compare(args.stock, args.vive, p, decoder_options), files)
        print(f"{len(files)} VP9 files, {sum(sizes):,} decoded bytes matched")


if __name__ == "__main__":
    main()
