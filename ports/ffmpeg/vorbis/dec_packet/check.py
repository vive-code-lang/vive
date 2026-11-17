"""Compare decoder replacement headers, early or invalid audio and subsequent frames."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_client


def check(stock, checked, samples, out):
    out.mkdir(parents=True, exist_ok=True)
    clients = [compile_client(build, HERE / "reconfiguration.c", out / name)
               for build, name in ((stock, "stock"), (checked, "checked"))]
    for name in ("1.0-test_small", "mono_small", "6", "lsp-test2_small"):
        traces = []
        for client in clients:
            sample = samples / "vorbis" / (name + ".ogg")
            run = subprocess.run([client, sample], capture_output=True, check=True)
            (out / f"{name}-{client.name}.trace").write_bytes(run.stdout)
            traces.append(run.stdout)
        if traces[0] != traces[1] or b"\nframe " not in traces[0]:
            raise ValueError(f"decoder header or frame trace differs for {name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    check(args.stock, args.checked, args.samples, args.out.resolve())
