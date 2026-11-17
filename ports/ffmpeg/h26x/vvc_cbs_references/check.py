"""Check VVC reference lists and prediction weights against FFmpeg and original FATE frames."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shlex
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from h26x.cbs.check import remux
from h26x.tests.cbs_probe import compile_probe
from h26x.vvc_cbs_references.build import ROOTS
from h26x.vvc_parser.check import fate_targets


def direct(pristine, native, checked, work, cc):
    results = []
    focused = []
    for label, build in (("pristine", pristine), ("native", native), ("checked", checked)):
        names = subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_h266.o"], text=True).split()
        actual = {n.lstrip("_") for n in names if n.lstrip("_").startswith("vive_vvr_")}
        if actual != ({"vive_" + n for n in ROOTS} if label == "checked" else set()):
            raise ValueError(f"{label} registered unexpected workers {actual}")
        probe = compile_probe(build, work, HERE / "probe.c", cc, "probe-" + label)
        results.append(subprocess.check_output([probe, "common"]))
        focused.append([tuple(map(int, row.split()))
                        for row in subprocess.check_output([probe, "widths"]).splitlines()])
    if not results[0] or results[0] != results[1] or results[1] != results[2]:
        for label, observations in zip(("native", "checked"), results[1:]):
            if observations != results[0]:
                pos = next((i for i, (a, b) in enumerate(zip(results[0], observations)) if a != b),
                           min(len(observations), len(results[0])))
                raise ValueError(f"{label} differs at byte {pos}: {results[0][pos:pos+80]!r} vs {observations[pos:pos+80]!r}")
    summary = results[0].splitlines()[-1].decode().split()
    if summary[:1] != ["summary"]:
        raise ValueError("incomplete syntax observation stream")
    print(f"{summary[1]} independent typed cases, {summary[2]} reads and {summary[3]} writes; "
          f"{len(results[0])} state, trace, cursor, canary and diagnostic bytes match in all three builds")
    old, reference, surface = focused
    if reference != surface:
        raise ValueError(f"corrected-native and Surface boundaries differ: {focused}")
    widths = (256, 0xabcd, 0x12345)
    if tuple(r[4] for r in old[:3]) != (0, 0xcd, 0x2345) or tuple(r[4] for r in surface[:3]) != widths:
        raise ValueError(f"field width controls differ: {focused}")
    if old[0][2] != old[0][3] - 1 or any(ret or at != bits for _, ret, at, bits, _ in surface[:3]):
        raise ValueError(f"weighted non-first short term sign or complete-field cursor differs: {focused}")
    if old[3][1:4] != (0, 5, 5) or surface[3][1] >= 0 or surface[3][2:4] != (4, 5):
        raise ValueError(f"64-layer row selected a non-predecessor reference: {focused}")
    print("POC delta 256, long-term POC 43981, cycle 74565 and the 64-layer neighbor-row refusal verified")


def fate(work, samples, source, checked, target, sample):
    name, options = target
    directory = work / name
    results = directory / "tests/data/fate"
    results.mkdir(parents=True)
    raw = work / (name + ".vvc")
    changed, _ = remux(checked / "ffmpeg", "vvc", sample, "vvc_metadata=aud=insert")
    raw.write_bytes(changed)
    opts = [raw if str(arg) == str(sample) else arg for arg in options]
    cmd = shlex.join(["framecrc", *map(str, opts)])
    subprocess.run([source / "tests/fate-run.sh", "fate-" + name, samples, "", checked, cmd], cwd=directory, check=True)
    if (results / (name + ".rep")).read_text().split(":")[:2] != [name, "0"]:
        raise ValueError(f"{name} decoded reference differs")
    return name


def check(pristine, native, checked, samples, cc):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        direct(pristine, native, checked, work, cc)
        specific = ("vvc/rpr-weighted-pred.vvc", "vvc/vvc_frames_with_ltr.vvc",
                    "vvc/curr-ltrp-alias.vvc", "vvc-conformance/WP_A_3.bit")
        for filename in specific:
            sample = samples / filename
            traces = [remux(b / "ffmpeg", "vvc", sample, "trace_headers", trace=True) for b in (native, checked)]
            a, b = [remux(build / "ffmpeg", "vvc", sample, "vvc_metadata=aud=insert")[0] for build in (native, checked)]
            if a != b or a == remux(native / "ffmpeg", "vvc", sample, None)[0] or not traces[0][1] or traces[0] != traces[1]:
                raise ValueError(f"registered metadata or trace differs for {filename}")
            print(f"{filename}: {len(a)} rewritten bytes and {len(traces[0][1])} trace rows match")
        jobs = []
        for target in fate_targets(pristine / "src", samples):
            name, opts = target
            source = Path(opts[opts.index("-i") + 1])
            jobs.append((work, samples, pristine / "src", checked, target, source))
        with ThreadPoolExecutor() as executor:
            done = list(executor.map(lambda args: fate(*args), jobs))
        print(f"{len(done)} VVC streams rewritten through registered CBS and decoded against their upstream FATE references")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("pristine", "native", "checked", "samples"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    check(args.pristine.resolve(), args.native.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc)
