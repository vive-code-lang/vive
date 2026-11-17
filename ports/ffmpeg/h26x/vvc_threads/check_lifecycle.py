"""Compare VVC frame workers, allocation failures, waits and error propagation."""
import argparse
import os
from pathlib import Path
import re
from shutil import copyfile
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.tests.sanitized_client import sanitized_client
from h26x.tests.vvc_conformance import decoded_references
from h26x.vvc_cbs.check import nals
from h26x.vvc_threads.build import ROOTS

UNIT = Path("libavcodec/vvc/thread.c")


def clients(stock, checked, work):
    original = sanitized_client(stock, UNIT, HERE / "lifecycle_probe.c", work / "original")
    overlay = work / "native-source"
    (overlay / UNIT.parent).mkdir(parents=True)
    copyfile(stock / "src" / UNIT, overlay / UNIT)
    subprocess.run(["git", "apply", HERE / "native-frame-owner.patch"], cwd=overlay, check=True,
                   env=os.environ | {"GIT_CEILING_DIRECTORIES": str(work)})
    native = sanitized_client(stock, UNIT, HERE / "lifecycle_probe.c", work / "native",
                              "-I" + str(overlay))
    surface = sanitized_client(checked, UNIT, HERE / "lifecycle_probe.c", work / "surface")
    return original, native, surface


def damaged_streams(samples):
    for name, index, failure in (("vvc/wpp-single-slice-pic.vvc", 0, "stage"),
                                 ("vvc-conformance/TILE_A_2.bit", 0, "stage"),
                                 ("vvc-conformance/RPR_A_4.bit", 3, "stage"),
                                 ("vvc/vvc_frames_with_ltr.vvc", 7, "missing")):
        units = nals((samples / name).read_bytes())
        i = [i for i, nal in enumerate(units) if nal[4] >> 3 <= 10][index]
        # Damage a coded slice after real decoded references wherever available.
        # In the multi-slice case the omitted slices leave CTUs unassigned.
        yield name, index, failure, b"".join(units[:i]) + units[i][:max(16, len(units[i]) // 8)]


def decode_damage(build, data, threads):
    p = subprocess.run([build / "ffmpeg", "-nostdin", "-v", "error", "-xerror", "-threads", str(threads),
                        "-f", "vvc", "-i", "pipe:0", "-map", "0:v:0", "-c:v", "rawvideo",
                        "-f", "framecrc", "pipe:1"], input=data, capture_output=True)
    stages = frozenset(re.findall(rb"frame\s+\d+, ([A-Z]+)\([^\r\n]+?failed with (-?\d+)", p.stderr))
    missing = b"not belong to any slice" in p.stderr
    frames = tuple(line for line in p.stdout.splitlines() if line[:1].isdigit())
    return p.returncode, stages, missing, frames


def check(stock, checked, samples, threads, *, error_control=None):
    expected = {"vive_" + name for names in ROOTS.values() for name in names}
    for build, wanted in ((stock, set()), (checked, expected)):
        imports = {x.lstrip("_") for x in subprocess.check_output(["nm", "-u", build / UNIT.with_suffix(".o")],
                                                                  text=True).split()
                   if x.lstrip("_").startswith("vive_vvc_thread_")}
        if imports != wanted:
            raise ValueError(f"{build}: unexpected registered VVC executor imports {imports}")
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        original, native, surface = clients(stock, checked, work)
        observations = {
            "grid": "task scores and row progress match through reuse and resize",
            "invalid-slices": "duplicate and missing CTUs produce the same errors",
            "wait": "both counters drain before completion and the worker returns its decode error",
        }
        for case, message in observations.items():
            rows = [subprocess.check_output([client, case]) for client in (original, native, surface)]
            if not rows[0] == rows[1] == rows[2]:
                raise ValueError(f"{case}: registered state differs")
            print(f"{case}: {message}")
        for case, symptom in (("double-free", b"attempting double-free"), ("failed-resize", b"heap-use-after-free")):
            baseline = subprocess.run([original, case], capture_output=True)
            if baseline.returncode == 0 or symptom not in baseline.stderr:
                raise ValueError(f"{case}: stock did not reproduce the stale frame pointer")
            for client in (native, surface):
                subprocess.run([client, case], check=True)
            print(f"{case}: original ASan detects {symptom.decode()}; corrected native and Surface return cleanly")
        for client in (native, surface):
            subprocess.run([client, "allocation"], check=True)
        print("all five failed resize allocations and resource initializations clean up and retry")
        for name, index, expected_failure, data in damaged_streams(samples):
            native = stock if error_control is None else error_control
            control, port = [decode_damage(b, data, threads) for b in (native, checked)]
            rc, stages, missing, frames = control
            if error_control is not None:
                pristine = decode_damage(stock, data, threads)
                if pristine != control:
                    print(f"{name}: stock exit {pristine[0]} with {len(pristine[3])} frames; "
                          f"corrected native exit {rc} with {len(frames)} frames")
            if control != port or (index and expected_failure == "stage" and not frames) or (expected_failure == "stage" and (rc == 0 or not stages)) or (
                    expected_failure == "missing" and not missing):
                raise ValueError(f"{name}: native {control}, Surface {port}")
            print(f"{name}: {expected_failure}, exit {rc}, {len(frames)} completed frames")
        decoded_references(checked, samples, work / "fate", threads=threads)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--threads", type=int, default=4)
    cli.add_argument("--error-control", type=Path, help="matched native FFmpeg build for damaged stream statuses")
    a = cli.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples.resolve(), a.threads,
          error_control=a.error_control.resolve() if a.error_control else None)
