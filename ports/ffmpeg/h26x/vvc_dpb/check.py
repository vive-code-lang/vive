"""Compare VVC DPB ordering, picture admission and failed output through registered FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.tests.vvc_conformance import decoded_references
from h26x.vvc_dpb.build import ROOTS
from upstream.qoi_upstream_check import link_line
from upstream.registered_client import registered_object

UNIT = Path("libavcodec/vvc/refs.c")


def client(build, work, mode):
    names = subprocess.check_output(["nm", "-u", build / UNIT.with_suffix(".o")], text=True).split()
    expected = {"vive_" + root for root in ROOTS}
    actual = expected & {n.lstrip("_") for n in names}
    if actual != (expected if mode == "checked" else set()):
        raise ValueError(f"{build}: unexpected VVC DPB imports {actual}")
    obj = registered_object(build, UNIT, HERE / "probe.c", work / (mode + ".o"))
    cmd = [v for v in link_line(build) if not v.endswith(".o")]
    exe = work / mode
    cmd[1:1] = [obj]
    cmd[cmd.index("-o") + 1] = exe
    subprocess.run(cmd, cwd=build, check=True)
    return exe


def compare(programs, args):
    a, b = (subprocess.check_output([p, *args]) for p in programs)
    if not b or a != b:
        i = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
        raise ValueError(f"VVC DPB mismatch at byte {i}: {a[max(0,i-20):i+80]!r} / {b[max(0,i-20):i+80]!r}")
    return b


def run(native, checked, samples):
    with tempfile.TemporaryDirectory() as temp:
        w = Path(temp)
        programs = [client(b, w, label) for b, label in ((native, "native"), (checked, "checked"))]
        tape = compare(programs, [])
        print(f"384 DPB histories; {len(tape.splitlines()):,} matching lookup, bump, output and failure observations")
        for src in ("vvc-conformance/BUMP_A_2.bit", "vvc-conformance/CROP_B_4.bit",
                    "vvc-conformance/RPR_A_4.bit", "vvc/vvc_frames_with_ltr.vvc",
                    "vvc/curr-ltrp-alias.vvc", "vvc/Hierarchical.bit"):
            counts = [len(compare(programs, [samples / src, str(n)]).splitlines()) for n in (1, 4)]
            print(f"{src}: picture types, flags, crops and timestamps match on {counts} emitted frames")
        decoded_references(checked, samples, w / "fate")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("native", "checked", "samples"):
        cli.add_argument(name, type=Path)
    a = cli.parse_args()
    run(a.native.resolve(), a.checked.resolve(), a.samples.resolve())
