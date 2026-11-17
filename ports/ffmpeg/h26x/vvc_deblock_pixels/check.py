"""Compare all six registered VVC loop-filter slots and count checked calls on optional streams."""
import argparse
from pathlib import Path
import subprocess
import tempfile

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("stream", nargs="*", type=Path)
    parser.add_argument("--neutral-ladf", type=Path, help="enable zero-offset LADF on this stream")
    args = parser.parse_args()
    build = args.candidate.resolve()
    subprocess.run(["make", "-f", "Makefile", "-f", Path(__file__).with_name("check.mk").resolve(),
                    "vvc-deblock-client", f"STOCK_SOURCE={args.stock.resolve() / 'src'}"], cwd=build, check=True)
    subprocess.run([build / "vvc-deblock-client"], check=True)
    if args.stream:
        subprocess.run([build / "vvc-deblock-client", *(f.resolve() for f in args.stream)], check=True)
    if args.neutral_ladf:
        subprocess.run(["make", "-f", "Makefile", "-f", Path(__file__).with_name("check.mk").resolve(),
                        "vvc-ladf-variant"], cwd=build, check=True)
        with tempfile.TemporaryDirectory() as tmp:
            variant = Path(tmp) / "ladf.vvc"
            original = args.neutral_ladf.resolve()
            subprocess.run([build / "vvc-ladf-variant", original, variant], check=True)
            def frames(target, path):
                return subprocess.check_output([target / "ffmpeg", "-threads", "1", "-v", "error", "-i", path,
                                                "-map", "0:v:0", "-f", "framemd5", "-"])
            control = frames(args.stock.resolve(), original)
            if frames(args.stock.resolve(), variant) != control or frames(build, variant) != control:
                raise SystemExit("neutral LADF changed a decoded frame")
            subprocess.run([build / "vvc-deblock-client", "--expect-ladf", variant], check=True)
            print("zero-offset LADF preserved every decoded frame")
