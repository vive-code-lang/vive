"""Compare decoded VVC reference lists, partial failures and DPB cleanup."""
import argparse
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h26x.hevc_cbs.check import compile_options
from h26x.tests.vvc_conformance import decoded_references
from upstream.avcodec_client import compile_client


def observed(exe, wide):
    return subprocess.run([exe, "wide" if wide else "ordinary"], capture_output=True)


def mixed_lists(ffmpeg, stream):
    run = subprocess.run([ffmpeg, "-nostdin", "-v", "info", "-f", "vvc", "-i", stream,
                          "-map", "0:v:0", "-c:v", "copy", "-bsf:v", "trace_headers", "-f", "vvc", "pipe:1"],
                         capture_output=True, check=True)
    lists = []
    for index, short in re.findall(rb"st_ref_pic_flag\[(\d+)\]\s+[01]+\s+=\s+([01])", run.stderr):
        if index == b"0":
            lists.append([])
        if lists:
            lists[-1].append(int(short))
    mixed = [entries for entries in lists if 0 in entries and 1 in entries]
    if not mixed:
        raise ValueError("the long-term conformance stream did not contain mixed short/long reference lists")
    print(f"{stream.name}: {len(mixed)} real mixed RPL syntax lists; first has {len(mixed[0])} entries")


def check(stock, native, checked, samples, cc):
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        probes = [compile_client(build, HERE / "probe.c", work / name, cc=cc, flags=("-DHAVE_AV_CONFIG_H", *compile_options(build))) for name, build in
                  (("stock",stock),("native",native),("surface",checked))]
        for wide in (False, True):
            original, corrected, actual = [observed(p,wide) for p in probes]
            corrected.check_returncode()
            actual.check_returncode()
            if corrected.stdout != actual.stdout or not actual.stdout:
                raise ValueError("decoded references, CTB bindings, failure or frame teardown differs")
            if not wide:
                original.check_returncode()
                if original.stdout != actual.stdout:
                    raise ValueError("ordinary mixed POCs differ from FFmpeg 8.1.1")
            else:
                # These intentionally expose FFmpeg 8.1.1's byte-sized
                # inline POC storage. Header POCs retain all 10 bits.
                print(f"Original wide-Poc probe exited {original.returncode}: {original.stderr.decode().strip()}")
            print(f"{len(actual.stdout.splitlines())} {'10-bit' if wide else 'ordinary'} "
                  f"mixed decoded reference lists and cleanup outcomes, {len(actual.stdout):,} identical state bytes")
        mixed_lists(checked / "ffmpeg", samples / "vvc/vvc_frames_with_ltr.vvc")
        decoded_references(checked, samples, work)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "corrected_native", "checked", "samples"):
        p.add_argument(name, type=Path)
    p.add_argument("--cc", default="cc")
    a = p.parse_args()
    check(a.stock.resolve(),a.corrected_native.resolve(),a.checked.resolve(),a.samples.resolve(),a.cc)
