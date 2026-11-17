"""Compare all registered VVC inter-pixel callbacks and decoded conformance planes."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tests"))
from decoded_planes import compare_planes

STREAMS = ("10b422_L_5.bit", "ACT_A_3.bit", "APSALF_A_2.bit", "APSLMCS_D_1.bit", "BOUNDARY_A_3.bit")


def callbacks(stock, vive):
    program = "vvc-inter-pixels-probe"
    with tempfile.TemporaryFile() as receipt:
        with subprocess.Popen([stock / program, "write"], stdout=subprocess.PIPE, stderr=receipt) as source:
            try:
                result = subprocess.run([vive / program, "compare"], stdin=source.stdout, capture_output=True)
            finally:
                source.stdout.close()
            source.wait()
        receipt.seek(0)
        original = receipt.read()
    if result.returncode or source.returncode or original != result.stderr:
        raise RuntimeError(f"stock exit {source.returncode}: {original.decode()}"
                           f"Vive exit {result.returncode}: {result.stderr.decode()}")
    return original.decode().strip()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    parser.add_argument("samples", type=Path)
    args = parser.parse_args()
    stock, vive = args.stock.resolve(), args.vive.resolve()
    result = {"callbacks": callbacks(stock, vive), "plane_bytes": {}}
    for name in STREAMS:
        stream = args.samples / "vvc-conformance" / name
        result["plane_bytes"][name] = compare_planes(stock / "ffmpeg", stream, vive / "ffmpeg", stream)
    print(json.dumps(result, indent=2))
