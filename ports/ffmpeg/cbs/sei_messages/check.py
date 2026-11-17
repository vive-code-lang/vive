"""Qualify shared CBS SEI editing, ownership corrections and all three registered codecs."""
import argparse
import os
import re
from collections import Counter
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[1]
sys.path[:0] = [str(PORT), str(PORT / "upstream")]
from cbs.sei_messages.build import ROOTS
from h26x.cbs.check import remux
from qoi_upstream_check import link_line
from upstream.registered_client import registered_object


def client(build, tmp, cc, variant, extra=()):
    obj, exe = tmp / (variant + ".o"), tmp / variant
    subprocess.run([cc, "-std=c11", "-O2", "-DHAVE_AV_CONFIG_H", "-I", build, "-I", build / "src",
                    "-c", HERE / "probe.c", "-o", obj], check=True)
    args = [word for word in link_line(build) if not word.endswith(".o")]
    args[1:1] = [obj, *extra]
    args[args.index("-o") + 1] = exe
    subprocess.run(args, cwd=build, check=True)
    return exe


def native_fix(stock, tmp):
    rel = Path("libavcodec/cbs_sei.c")
    tree = tmp / "original"
    dest = tree / rel
    dest.parent.mkdir(parents=True)
    shutil.copyfile(stock / "src" / rel, dest)
    subprocess.run(["git", "apply", HERE / "native-message-ownership.patch"], cwd=tree,
                   env=os.environ | {"GIT_CEILING_DIRECTORIES": str(tmp)}, check=True)
    return registered_object(stock, rel, dest, tmp / "corrected-sei.o")


def roots(build):
    words = subprocess.check_output(["nm", "-u", build / "libavcodec/cbs_sei.o"], text=True).split()
    return {w.lstrip("_") for w in words if w.lstrip("_").startswith("vive_seim_")}


def repair_observations(prog, corrected):
    data = subprocess.check_output([prog, "repairs", *(["corrected"] if corrected else [])], text=True)
    rows = data.splitlines()
    def matches(prefix):
        return [line for line in rows if line.startswith(prefix)]
    expected_failure = "failed content -12 rows " + ("0" if corrected else "1")
    expected_row = "reused row 0 0 0 0 0" if corrected else "reused row 1 1 1 7 19"
    if matches("failed content") != [expected_failure] * 3 or matches("reused row") != [expected_row] * 3:
        raise ValueError(f"unexpected refusal or recycled message ownership: {data}")
    if matches("finalizers") != ["finalizers 2"] * 3:
        raise ValueError(f"two finalizers did not run for each codec: {data}")
    placement = [next(i for i, u in enumerate(line.split()[3:]) if u.endswith("/1")) for line in matches("order")]
    if placement != ([1, 1, 2, 1, 2] if corrected else [3] * 5):
        raise ValueError(f"message placement at the highest VCL type differs: {placement}")
    empty = [list(map(int, line.split()[2::2])) for line in matches("last message")]
    if corrected:
        if empty != [[0, 0, 0]] * 3 or len(matches("opaque")) != 3:
            raise ValueError(f"empty NAL removal or opaque preservation failed: {data}")
    elif len(empty) != 3 or any(n != 1 or nbytes <= 0 or ret >= 0 for n, nbytes, ret in empty):
        raise ValueError(f"the pinned empty SEI failure did not reproduce: {empty}")
    return data


def frames(exe, fmt, path):
    return subprocess.check_output([exe, "-v", "error", "-f", fmt, "-i", path, "-map", "0:v:0",
                                    "-threads", "1", "-f", "framecrc", "-"], stderr=subprocess.PIPE)


def check(stock, checked, samples, cc):
    if roots(stock) or roots(checked) != {"vive_" + n for n in ROOTS}:
        raise ValueError(f"the registered SEI object has unexpected roots: {roots(checked)}")
    streams = (("h264", samples / "h264-conformance/AUD_MW_E.264", "h264_metadata=sei_user_data=00112233445566778899aabbccddeeff+Surface"),
               ("hevc", samples / "hevc-conformance/AMP_A_Samsung_4.bit", "hevc_metadata=aud=insert"),
               ("vvc", samples / "vvc/Hierarchical.bit", "vvc_metadata=aud=insert"))
    with tempfile.TemporaryDirectory() as d:
        tmp = Path(d)
        old = client(stock, tmp, cc, "stock")
        fixed_object = native_fix(stock, tmp)
        fixed = client(stock, tmp, cc, "native", [fixed_object])
        reference_ffmpeg = tmp / "ffmpeg"
        link = link_line(stock)
        link[1:1] = [fixed_object]
        link[link.index("-o") + 1] = reference_ffmpeg
        subprocess.run(link, cwd=stock, check=True)
        new = client(checked, tmp, cc, "surface")
        records = [subprocess.check_output([program, "schema"]) for program in (old, fixed, new)]
        if not records[0] or len(set(records)) != 1:
            raise ValueError("descriptor, finalizer or iterator results differ")
        print(f"{len(records[0].splitlines())} descriptor, allocation, child release and iterator observations match")
        original = repair_observations(old, False)
        corrected = repair_observations(fixed, True)
        if original == corrected or repair_observations(new, True) != corrected:
            raise ValueError("Surface and corrected native ownership or VCL placement differ")
        print("Three codecs reproduce recycled aliases, failed insertions and invalid empty SEI upstream; both corrected builds place and reread their messages")
        for family, (fmt, src, filters) in enumerate(streams):
            before = frames(stock / "ffmpeg", fmt, src)
            if not before:
                raise ValueError(f"no decoded reference for {src}")
            for prefix in ((1,) if family == 0 else (1, 0)):
                outputs = []
                for program in (fixed, new):
                    added = tmp / (program.name + ".added." + fmt)
                    removed = tmp / (program.name + ".removed." + fmt)
                    subprocess.run([program, "stream", str(family), str(prefix), src, added, removed], check=True,
                                   stdout=subprocess.DEVNULL)
                    outputs.append((added.read_bytes(), removed.read_bytes()))
                if outputs[0] != outputs[1] or not outputs[0][0] or outputs[0][0] == outputs[0][1]:
                    raise ValueError(f"SEI insertion or removal differs for {fmt} prefix={prefix}")
                if any(frames(checked / "ffmpeg", fmt, path) != before for path in (added, removed)):
                    raise ValueError(f"SEI edit changed a frame for {fmt} prefix={prefix}")
                print(f"{fmt} {'prefix' if prefix else 'suffix'}: {len(outputs[1][0])} inserted and {len(outputs[1][1])} removed bytes, same decoded frames")
            # FFmpeg's H.264 metadata filter uses this API directly. HEVC/VVC
            # also rewrite the shared message transport when they add the AUD.
            old_bytes, expected, actual = (remux(program, fmt, src, filters)[0]
                                            for program in (stock / "ffmpeg", reference_ffmpeg, checked / "ffmpeg"))
            if not actual or expected != actual or actual == remux(stock / "ffmpeg", fmt, src, None)[0]:
                raise ValueError(f"registered {fmt} filter did not reproduce the corrected edited bytes")
            if old_bytes != expected:
                def units(data):
                    return [u.rstrip(b"\0") for u in re.split(rb"\x00\x00(?:\x00)?\x01", data) if u]
                left, right = units(old_bytes), units(expected)
                if fmt != "h264" or Counter(left) != Counter(right) or (
                    [u for u in left if u[0] & 31 != 6] != [u for u in right if u[0] & 31 != 6]
                ):
                    raise ValueError(f"registered {fmt} filter changed more than the corrected SEI positions")
                print(f"{fmt}: {len(right)} identical NAL payloads; the filter now places prefix SEI before an IDR")
            print(f"{fmt} registered metadata filter: {len(actual)} bytes match the corrected native output")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "samples"):
        cli.add_argument(name, type=Path)
    cli.add_argument("--cc", default=os.environ.get("CC", "cc"))
    args = cli.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), args.samples.resolve(), args.cc)
