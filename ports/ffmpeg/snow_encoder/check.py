"""Compare the public Snow encoder’s packets, reconstructions, per-plane errors and rate control."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from snow_encoder.ratecontrol_check import check_two_pass


def probe(build, archive, output, source="packet"):
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE.parent / "h26x/service_check.mk",
                    f"CHECK_SOURCE={HERE / (source + '_check.c')}", f"CHECK_LIB={archive}",
                    f"CHECK_OUT={output}", output], cwd=build, check=True)
    if source != "packet":
        subprocess.run([output], check=True)
    return output


def compare(executables, case):
    a, b = [subprocess.run([exe, *map(str, case)], capture_output=True) for exe in executables]
    if a.returncode or b.returncode or a.stdout != b.stdout or a.stderr != b.stderr:
        length = min(len(a.stdout), len(b.stdout))
        first = next((i for i in range(length) if a.stdout[i] != b.stdout[i]), length)
        raise ValueError(f"Snow encoder {case}: status {a.returncode}/{b.returncode}, "
                         f"first different byte {first}, summaries {a.stderr!r}/{b.stderr!r}")
    return tuple(map(int, a.stderr.split()))


def check(stock, candidate, archive):
    with TemporaryDirectory(prefix="ffmpeg-snow-encoder-") as temp, ThreadPoolExecutor() as pool:
        work = Path(temp)
        jobs = [pool.submit(probe, build, archive, work / name) for name, build in (("stock",stock),("vive",candidate))]
        direct = [pool.submit(probe,stock,archive,work / name,name)
                  for name in ("syntax", "coefficients", "blocks", "search_setup", "refinement", "lifecycle")]
        passes = pool.submit(check_two_pass,stock,candidate,work / "two-pass")
        executables = [job.result() for job in jobs]
        for job in direct:
            job.result()
        modes = [(0,"gray",1,1,0),(0,"yuv420p",0,1,4),(0,"yuv410p",1,1,4),
                 (0,"yuv444p",1,3,6),(1,"yuv420p",0,1,4),(2,"yuv444p",1,1,4),
                 (3,"yuv420p",1,1,0),(4,"yuv420p",1,1,4)]
        cases = [(mode,fmt,pred,search,cpu,q) for mode,fmt,pred,search,q in modes for cpu in (0,1)]
        rows = [job.result() for job in [pool.submit(compare,executables,c) for c in cases]]
        passes.result()
        packets, frames, encoded = map(sum, zip(*rows))
        print(f"{len(cases)} Snow public encodes matched in {packets} packets, {encoded} bytes, "
              f"{frames} reconstructed frames, per-plane errors, quality side data and first-pass reports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "candidate", "archive"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    check(args.stock.resolve(),args.candidate.resolve(),args.archive.resolve())
