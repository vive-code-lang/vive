"""Relink the registered RGB24 decoder to each checked loop, then qualify before timing."""
import argparse
import json
import os
from pathlib import Path
from unittest.mock import patch
import shlex
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[2]
REPO = PORT.parents[1]
sys.path.insert(0, str(PORT))
from qtrle_check import Direct, chunk, cmd, repeat, sanitized
from qtrle_timing import driver, images

BASELINE = "e0ef85cc40af98180965efd6a411c82dcdf320e7"
MODES = ("stock", "baseline", "overlap", "stripe")


def sources(dest, experiment="selected"):
    dest.mkdir()
    (dest / "baseline.vive").write_bytes(cmd("git", "-C", REPO, "show", BASELINE + ":ports/ffmpeg/qtrle.vive"))
    if experiment == "selected":
        shutil.copy2(PORT / "qtrle.vive", dest / "stripe.vive")
        shutil.copy2(dest / "stripe.vive", dest / "overlap.vive")
        cmd("patch", "-s", dest / "overlap.vive", HERE / "overlap.patch")
    else:
        shutil.copy2(dest / "baseline.vive", dest / "cached.vive")
        cmd("patch", "-s", dest / "cached.vive", HERE / "one-read.patch")
        shutil.copy2(dest / "cached.vive", dest / "packed.vive")
        cmd("patch", "-s", dest / "packed.vive", HERE / "packed-repeat.patch")


def checked_decoder(source, reference, profile, native, runtime):
    link = profile / "link"
    link.mkdir(parents=True)
    objects = []
    for fn in ("qtrle_rgb24", "qtrle_rgb24_pass"):
        c = link / (fn + ".c")
        c.write_bytes(cmd(native, "export", source, fn, "vive_" + fn))
        obj = c.with_suffix(".o")
        cmd(os.environ.get("CC", "cc"), "-std=c11", "-O3", "-fPIC", "-I", runtime, "-c", c, "-o", obj)
        objects.append(obj)
    archive = link / "libvive_qtrle.a"
    cmd("ar", "rcs", archive, *objects)
    build = profile / "vive"
    shutil.copytree(reference / "vive", build, symlinks=True)
    config = build / "ffbuild/config.mak"
    current = config.read_text()
    assert "-L" + str(reference / "link") in current
    config.write_text(current.replace(str(reference / "link"), str(link)))
    for tool in ("ffmpeg", "ffprobe"):
        exe = tool + "_g"
        lines = subprocess.check_output(["make", "-snW", "libavcodec/libavcodec.a", "V=1", exe],
                                        cwd=build, text=True).splitlines()
        [args] = [shlex.split(line) for line in lines if " -o " + exe + " " in line]
        args[args.index("-lvive_qtrle")] = str(archive)
        subprocess.run(args, cwd=build, check=True)
        shutil.copy2(build / exe, build / tool)
    (profile / "stock").symlink_to(profile.parent / "stock")
    return build


def boundaries(decoder):
    """Exercise every four-pixel tail around a run, a short plane and bottom-up padding."""
    tested = 0
    for count in (2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 63, 64, 127, 128):
        for first in (0, 1, 2):
            for flipped in (0, 1):
                w, h = first + count, 2
                pitch, guard = w * 3 + 5, 13
                extent = pitch + w * 3
                colors = (bytes.fromhex("ff0081"), bytes.fromhex("25e734"))
                frame = bytearray([0xa6]) * (guard + extent + guard)
                want = frame.copy()
                packet = chunk(b"".join(bytes([1 + first]) + repeat(count, c) + b"\xff" for c in colors) + b"\0")
                for y, c in enumerate(colors):
                    at = guard + (1 - y if flipped else y) * pitch + first * 3
                    want[at:at + 3 * count] = c * count
                decoder.call(packet, frame, guard, extent, w, h, pitch, flipped, 1 if first else 2)
                assert frame == want
                decoder.call(packet, frame, guard, extent - 1, w, h, pitch, flipped, None)
                tested += 2
    return tested


def qualify(work, traces, receipt):
    info = json.loads(receipt.read_text())
    count = rgb_bytes = 0
    boundaries_per_variant = {}
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for name in MODES[1:]:
            sub = folder / name
            sub.mkdir()
            boundaries_per_variant[name] = boundaries(Direct(work / name, sub))
        for case in info["traces"]:
            profile, w, h = case["profile"], case["width"], case["height"]
            frames, first, _ = images(profile, w, h)
            expected = b"".join(frames[first:]) * 2
            for name in MODES:
                for hold in (0, 1):
                    actual = folder / "pixels.rgb"
                    row = cmd(work / ("driver-" + name), traces / f"{profile}-{w}.trace",
                              str(hold), "2", "qualify", actual)
                    ns, n, value = map(int, row.split())
                    assert ns == 0 and n == 2 * case["packets_per_cycle"] and value == case["qualification_sum"]
                    assert actual.read_bytes() == expected
                    count += n
                    rgb_bytes += len(expected)
    return {**info, "variants": MODES, "frames_against_independent_source_pixels": count,
            "rgb_bytes_compared": rgb_bytes, "packed_run_boundary_cases_per_checked_variant": boundaries_per_variant}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--experiment", choices=("selected", "first"), default="selected")
    p.add_argument("--reference", type=Path, required=True, help="completed stock and checked upstream QTRLE build")
    p.add_argument("--work", type=Path, required=True, help="new profile directory")
    p.add_argument("--native-c", type=Path, required=True)
    p.add_argument("--runtime", type=Path, default=REPO / "core/runtime")
    p.add_argument("--samples", type=Path)
    p.add_argument("--sanitizer-cc", help="separate sanitizer compiler when CC lacks its sanitizer runtime")
    a = p.parse_args()
    work, ref = a.work.resolve(), a.reference.resolve()
    work.mkdir(parents=True)
    if a.experiment == "first":
        MODES = ("stock", "baseline", "cached", "packed")
    sources(work / "sources", a.experiment)
    shutil.copytree(ref / "stock", work / "stock", symlinks=True)
    for name in MODES:
        stock = name == "stock"
        build = work / "stock" if stock else checked_decoder(work / "sources" / (name + ".vive"), ref,
                                                              work / name, a.native_c.resolve(), a.runtime)
        binary = driver(build, work, "stock" if stock else "vive")
        binary.rename(work / ("driver-" + name))
        if not stock:
            flags = ["--samples", a.samples.resolve()] if a.samples else ["--fate"]
            report = work / name / "functional.json"
            subprocess.run([sys.executable, PORT / "qtrle_check.py", "--out", work / name,
                            *([] if a.sanitizer_cc else ["--sanitize"]), *flags, "--report", report], check=True)
            if a.sanitizer_cc:
                with tempfile.TemporaryDirectory() as tmp, patch.dict(os.environ, CC=a.sanitizer_cc):
                    checks = json.loads(report.read_text())
                    checks["asan_ubsan_packets"] = sanitized(work / name, Path(tmp))
                    checks["sanitizer_compiler"] = cmd(a.sanitizer_cc, "--version").decode().splitlines()[0]
                    report.write_text(json.dumps(checks, indent=2) + "\n")
    result = qualify(work, ref / "bench", HERE.parent / "qualified-traces.json")
    (work / "qualified.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result["frames_against_independent_source_pixels"], "frames,", result["rgb_bytes_compared"], "RGB bytes")
