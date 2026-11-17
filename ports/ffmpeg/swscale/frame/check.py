"""Validate the frame slice API against row coverage, source pixels and repaired C."""
import argparse
import json
from pathlib import Path
from shutil import copyfile
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from swscale.registered.check import probe, replacement_object


def repaired(build, temp):
    originals = ("libswscale/swscale", "libswscale/utils")
    (temp / "libswscale").mkdir()
    for unit in originals:
        name = unit + ".c"
        copyfile(build / "src" / name, temp / name)
    subprocess.run(["git", "apply", HERE / "slice-contract.patch"], cwd=temp, check=True)
    return [replacement_object(build, unit, temp / (unit + ".o"), temp / (unit + ".c")) for unit in originals]


def outcomes(exe):
    return [json.loads(subprocess.check_output([exe, cpu], text=True)) for cpu in ("0", "1")]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    p.add_argument("--link", type=Path, required=True)
    p.add_argument("--cc", default="clang")
    a = p.parse_args()
    stock = a.stock.resolve()
    with TemporaryDirectory(prefix="vive-sws-session-") as tmp:
        work = Path(tmp)
        exes = [work / name for name in ("stock", "fixed", "surface")]
        source = HERE / "probe.c"
        probe(stock, exes[0], a.cc, None, source)
        probe(stock, exes[1], a.cc, None, source, objects=repaired(stock, work))
        probe(a.vive.resolve(), exes[2], a.cc, a.link.resolve(), source)
        original, fixed, candidate = (outcomes(exe) for exe in exes)
        if fixed != candidate:
            raise ValueError(f"fixed C and Surface differ: {fixed} vs {candidate}")
        progress = {"starts", "completed_inputs", "accepted_outputs"}
        for profile in candidate:
            if any(value for name, value in profile.items() if name not in progress):
                raise ValueError(f"range, lifetime or pixel oracle failed: {profile}")
            if min(profile[name] for name in progress) <= 0:
                raise ValueError(f"frame API did not produce output: {profile}")
        print(json.dumps({"cpu_dispatch": ["scalar", "native"], "pinned_stock": original,
                          "fixed_c_and_surface": candidate}, indent=2))
