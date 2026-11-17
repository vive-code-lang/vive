"""Compare registered floating and fixed AAC prediction and filtering state with FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_client


def check(stock, checked, out):
    out.mkdir(exist_ok=True, parents=True)
    clients = [compile_client(build, HERE / "client.c", out / name, flags=("-std=c17",))
               for name, build in (("stock", stock), ("vive", checked))]
    for name, cases in (("tns", 480), ("ltp", 192), ("main", 520), ("stereo", 240), ("coupling", 192)):
        runs = [subprocess.run([exe, name], capture_output=True, check=True) for exe in clients]
        if runs[0].stderr != runs[1].stderr:
            raise ValueError(f"AAC {name} emitted different diagnostics")
        traces = [run.stdout for run in runs]
        if traces[0] != traces[1]:
            for tag, data in zip(("stock", "vive"), traces):
                (out / (name + "-" + tag + ".bin")).write_bytes(data)
            at = next(i for i, (a, b) in enumerate(zip(*traces)) if a != b)
            raise ValueError(f"AAC {name} differs at byte {at}")
        print(f"{name}: {cases} configurations matched {len(traces[0])} bytes", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    a = p.parse_args()
    check(a.stock.resolve(), a.vive.resolve(), a.out.resolve())
