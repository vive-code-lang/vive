"""Exercise registered VVC progress ownership, reentry and threaded decoding."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.tests.sanitized_client import sanitized_client
from h26x.tests.vvc_conformance import decoded_references
from h26x.vvc_progress.build import ROOTS


def check(stock, native, checked, samples, threads):
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        correct = b"iambacz\n"
        for label, build in (("stock", stock), ("native", native), ("surface", checked)):
            obj = build / "libavcodec/vvc/refs.o"
            names = {word.lstrip("_") for word in subprocess.check_output(["nm", "-u", obj], text=True).split()
                     if word.lstrip("_").startswith("vive_vpg_")}
            if names != ({"vive_" + root for root in ROOTS} if label == "surface" else set()):
                raise ValueError(f"{build}: unexpected progress worker imports {names}")
            exe = sanitized_client(build, Path("libavcodec/vvc/refs.c"), HERE / "probe.c", work / label)
            subprocess.run([exe, "allocation"], check=True)
            if subprocess.check_output([exe, "recycle"]) != b"1\n":
                raise ValueError(f"{label}: frame completion missed its replacement tracker")
            seq = subprocess.check_output([exe, "reentry"])
            release = subprocess.run([exe, "release"], capture_output=True)
            executor = subprocess.run([exe, "executor"], capture_output=True)
            if label == "stock":
                if any(not r.returncode or b"heap-use-after-free" not in r.stderr for r in (release, executor)) or seq == correct:
                    raise ValueError("stock failed to reproduce the stale next pointer")
                print(f"stock ASan found the stale listener after direct and FFExecutor callbacks; "
                      f"reentry delivered {seq.decode().strip()}")
            else:
                release.check_returncode()
                executor.check_returncode()
                threaded = subprocess.check_output([exe, "race"])
                if release.stdout != b"1\n" or executor.stdout != b"1\n" or seq != correct or threaded != b"256\n":
                    raise ValueError(f"{label}: direct {release.stdout!r}, executor {executor.stdout!r}, "
                                     f"reentry {seq!r}, concurrent {threaded!r}")
                print(f"{label}: allocation refusal released initialized resources, reentry delivered "
                      f"{seq.decode().strip()}, FFExecutor retired its task, 256 owned listeners fired exactly once")
                decoded_references(build, samples, work / (label + "-fate"), threads=threads)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "native", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--threads", type=int, default=4)
    a = p.parse_args()
    check(a.stock.resolve(), a.native.resolve(), a.checked.resolve(), a.samples.resolve(), a.threads)
