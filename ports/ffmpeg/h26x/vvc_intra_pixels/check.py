"""Compare VVC's registered predictors and native decoded planes on two FFmpeg builds."""
import argparse
import filecmp
import json
from pathlib import Path
import subprocess
import tempfile


BITSTREAMS = (
    "10b422_L_5.bit", "ACT_A_3.bit", "APSALF_A_2.bit",
    "APSLMCS_D_1.bit", "BOUNDARY_A_3.bit",
)
PROBE = "vvc-intra-pixels-probe"


def predictors(stock, vive):
    coefficients = [subprocess.check_output([build / PROBE, "matrices"]) for build in (stock, vive)]
    if coefficients[0] != coefficients[1]:
        raise ValueError("VVC MIP coefficient or mode address differs")
    with tempfile.TemporaryFile() as reference_log:
        with subprocess.Popen([stock / PROBE, "write"], stdout=subprocess.PIPE,
                              stderr=reference_log) as writer:
            try:
                check = subprocess.run([vive / PROBE, "compare"], stdin=writer.stdout,
                                       stderr=subprocess.PIPE, text=True)
            finally:
                writer.stdout.close()
            writer.wait()
        reference_log.seek(0)
        reference = reference_log.read().decode()
    if writer.returncode or check.returncode or reference != check.stderr:
        raise RuntimeError(f"stock exit {writer.returncode}: {reference}"
                           f"Vive exit {check.returncode}: {check.stderr}")
    return {key: int(value) for key, value in
            (field.split("=") for field in reference.split())}


def decode(binary, stream, destination, progress):
    subprocess.run([binary, "-v", "error", "-xerror", "-nostats", "-progress", progress,
                    "-c:v", "vvc", "-i", stream, "-map", "0:v:0", "-fps_mode", "passthrough",
                    "-c:v", "rawvideo", "-f", "rawvideo", "-y", destination], check=True)
    fields = dict(line.split("=", 1) for line in progress.read_text().splitlines())
    if fields["progress"] != "end" or int(fields["frame"]) < 1:
        raise RuntimeError(f"incomplete decode of {stream} by {binary}")
    return int(fields["frame"])


def verify(stock, vive, samples):
    result = {"predictors": predictors(stock, vive), "media": {}}
    with tempfile.TemporaryDirectory() as temporary:
        scratch = Path(temporary)
        for name in BITSTREAMS:
            stream = samples / "vvc-conformance" / name
            stock_raw, vive_raw = scratch / "stock.raw", scratch / "vive.raw"
            frames = decode(stock / "ffmpeg", stream, stock_raw, scratch / "stock.log")
            actual = decode(vive / "ffmpeg", stream, vive_raw, scratch / "vive.log")
            if frames != actual or not filecmp.cmp(stock_raw, vive_raw, shallow=False):
                raise RuntimeError(f"decoded frames differ for {name}")
            result["media"][name] = {"frames": frames, "raw_bytes": stock_raw.stat().st_size}
            stock_raw.unlink()
            vive_raw.unlink()
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path, help="stock FFmpeg build with the registered probe")
    parser.add_argument("vive", type=Path, help="Vive FFmpeg build with the registered probe")
    parser.add_argument("samples", type=Path, help="FATE sample root")
    args = parser.parse_args()
    print(json.dumps(verify(args.stock.resolve(), args.vive.resolve(), args.samples), indent=2))
