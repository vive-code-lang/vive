"""Compare registered VVC cross-component prediction and native decoded planes."""
import argparse
import filecmp
import json
from pathlib import Path
import re
import subprocess
import tempfile


BITSTREAMS = (
    "CodingToolsSets_A_2.bit", "APSALF_A_2.bit", "APSLMCS_D_1.bit",
    "10b422_L_5.bit", "ACT_A_3.bit", "BOUNDARY_A_3.bit",
)


def callbacks(stock, vive):
    with tempfile.TemporaryFile() as stock_log:
        with subprocess.Popen([stock / "vvc-cclm-probe", "write"], stdout=subprocess.PIPE,
                              stderr=stock_log) as writer:
            try:
                check = subprocess.run([vive / "vvc-cclm-probe", "compare"], stdin=writer.stdout,
                                       stderr=subprocess.PIPE, text=True)
            finally:
                writer.stdout.close()
            writer.wait()
        stock_log.seek(0)
        reference = stock_log.read().decode()
    if writer.returncode or check.returncode or reference != check.stderr:
        raise RuntimeError(f"stock exit {writer.returncode}: {reference}"
                           f"Vive exit {check.returncode}: {check.stderr}")
    calls, size = re.fullmatch(r"(\d+) registered CCLM calls, (\d+) chroma plane bytes\s*", reference).groups()
    return {"calls": int(calls), "bytes": int(size)}


def decode(binary, stream, raw, progress):
    subprocess.run([binary, "-v", "error", "-xerror", "-nostats", "-progress", progress,
                    "-c:v", "vvc", "-i", stream, "-map", "0:v:0", "-fps_mode", "passthrough",
                    "-c:v", "rawvideo", "-f", "rawvideo", "-y", raw], check=True)
    fields = dict(line.split("=", 1) for line in progress.read_text().splitlines())
    if fields["progress"] != "end" or int(fields["frame"]) < 1:
        raise RuntimeError(f"incomplete decode of {stream} by {binary}")
    return int(fields["frame"])


def verify(stock, vive, samples):
    result = {"callback": callbacks(stock, vive), "media": {}}
    with tempfile.TemporaryDirectory() as temporary:
        scratch = Path(temporary)
        for name in BITSTREAMS:
            stream = samples / "vvc-conformance" / name
            original, candidate = scratch / "stock.raw", scratch / "vive.raw"
            frames = decode(stock / "ffmpeg", stream, original, scratch / "stock.log")
            actual = decode(vive / "ffmpeg", stream, candidate, scratch / "vive.log")
            if actual != frames or not filecmp.cmp(original, candidate, shallow=False):
                raise RuntimeError(f"decoded frames differ for {name}")
            result["media"][name] = {"frames": frames, "raw_bytes": original.stat().st_size}
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("vive", type=Path)
    parser.add_argument("samples", type=Path)
    args = parser.parse_args()
    print(json.dumps(verify(args.stock.resolve(), args.vive.resolve(), args.samples), indent=2))
