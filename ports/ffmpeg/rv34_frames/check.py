"""Compare public RealVideo frame planes, API results, draining, and malformed packet recovery."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from difflib import unified_diff
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.native_probe import relink


def client(build, directory, name, cc):
    obj = directory / (name + ".o")
    exe = directory / name
    subprocess.run([cc, "-O2", "-I", build, "-I", build / "src", "-c", HERE / "check.c", "-o", obj], check=True)
    relink(build, obj, exe, probe=True)
    return exe


def compare(exes, case):
    args = list(map(str, case))
    observed = [subprocess.check_output([exe, *args], text=True) for exe in exes]
    if observed[0] != observed[1]:
        delta = unified_diff(observed[0].splitlines(), observed[1].splitlines(), "stock", "surface")
        raise ValueError(f"{case}\n" + "\n".join(delta))


def check(stock, surface, samples, cc):
    cases = []
    for codec, file in ((30, "rv30.rm"), (40, "spygames-2MB.rmvb")):
        path = samples / "real" / file
        cases.extend((path, "clean", threads, discard) for threads in (1, 4) for discard in (-16, 8, 32, 48))
        modes = ["full", "empty", "endian", "short-directory", "first-offset", "next-offset", "lookahead",
                 "short-tail", "missing-reference"]
        if codec == 40:
            modes.extend(("resize", "resize-failure"))
        cases.extend((path, mode, 1, -16) for mode in modes)
    with tempfile.TemporaryDirectory() as temporary:
        directory = Path(temporary)
        exes = [client(stock, directory, "stock", cc), client(surface, directory, "surface", cc)]
        with ThreadPoolExecutor() as pool:
            list(pool.map(lambda case: compare(exes, case), cases))
    print(f"{len(cases)} public RV30/RV40 packet scenarios matched stock")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("surface", type=Path)
    p.add_argument("samples", type=Path)
    p.add_argument("--cc", default="cc")
    a = p.parse_args()
    check(a.stock.resolve(), a.surface.resolve(), a.samples.resolve(), a.cc)
