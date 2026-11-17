"""Compare FDCTDSP dispatch, coefficients and optional interlaced DV encodes."""
import argparse
import filecmp
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link


def observe(build, output):
    exe = output.with_suffix(".bin")
    link = client_link(build)
    link[link.index("-o") + 1] = str(exe)
    link[1:1] = ["-std=c17", "-D_GNU_SOURCE", "-I.", "-Isrc", HERE / "check_dispatch.c"]
    subprocess.run(link, cwd=build, check=True)
    return subprocess.check_output([exe, output], text=True)


def compare_dv(stock, candidate, sample, work):
    for mode in ("int", "fastint"):
        outputs = []
        for name, build in (("stock", stock), ("candidate", candidate)):
            output = work / f"{name}-{mode}.dv"
            subprocess.run([
                build / "ffmpeg", "-v", "error", "-nostdin", "-y", "-i", sample,
                "-map", "0:v:0", "-frames:v", "4", "-an", "-threads:v", "1",
                "-vf", "scale=720:576:interl=1", "-pix_fmt", "yuv420p", "-r", "25",
                "-c:v", "dvvideo", "-dct", mode, "-flags:v", "+bitexact+ildct",
                "-fflags", "+bitexact", "-f", "dv", output,
            ], check=True)
            outputs.append(output)
        if outputs[0].stat().st_size != 4 * 144000 or not filecmp.cmp(*outputs, shallow=False):
            raise SystemExit(f"PAL DV {mode} produced different or incomplete output")
        print(f"PAL DV {mode} matched four frames")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--candidate", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--dv-sample", type=Path, help="interlaced PAL recording for the DV encoder")
    args = parser.parse_args()
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    stock_data = work / "stock.coefficients"
    candidate_data = work / "candidate.coefficients"
    expected = observe(args.stock.resolve(), stock_data)
    actual = observe(args.candidate.resolve(), candidate_data)
    if expected != actual:
        raise SystemExit("FDCTDSP selected different function identities")
    if not filecmp.cmp(stock_data, candidate_data, shallow=False):
        raise SystemExit("FDCTDSP produced different coefficients")
    print(f"{len(expected.splitlines())} dispatch pairs and {stock_data.stat().st_size // 2} coefficients matched")
    if args.dv_sample:
        compare_dv(args.stock.resolve(), args.candidate.resolve(), args.dv_sample.resolve(), work)
