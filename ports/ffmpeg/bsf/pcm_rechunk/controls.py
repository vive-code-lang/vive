"""Relink independent source changes into the public FFmpeg rechunk filter."""
import argparse
import json
import os
from pathlib import Path
import shlex
import subprocess

from build import HERE, PORT, SAN, library
from bsf.pcm_rechunk.check import WRAPPED, send, setup
from upstream.avclient import client_link

CHANGES = {
    "round": ("policy.vive", "set near 5", "set near 2"),
    "pad": ("policy.vive", "zero: set value 0", "zero: set value 17"),
    "pts": ("policy.vive", "step_pts: add next_pts pts count", "step_pts: add next_pts pts 9"),
    "again": ("filter.vive", "fetch_error: eq rc eof -> eof_stage failed", "fetch_error: jump eof_stage"),
}

def replace_registration(args, archive, registration):
    args[args.index("-lvive_pcm_rechunk")] = str(archive)
    if registration:
        args.insert(args.index("-lavcodec"), str(registration))

def local_registration(build, archive):
    name = "libavcodec/bsf/pcm_rechunk.o"
    recipe = subprocess.check_output(["make", "-snB", "V=1", name], cwd=build, text=True)
    args = next(shlex.split(row) for row in recipe.splitlines() if " -o " + name + " " in row)
    obj = archive.parent / "pcm_rechunk.o"
    products = {name: str(obj), str(Path(name).with_suffix(".d")): str(obj.with_suffix(".d"))}
    args = [products.get(item, item) for item in args]
    args.insert(1, "-I" + str(archive.parent))
    subprocess.run(args, cwd=build, check=True)
    return obj

def relink(build, archive, target, registration):
    recipe = subprocess.check_output(["make", "-snW", "libavcodec/libavcodec.a", "V=1", "ffmpeg_g"],
                                     cwd=build, text=True)
    line = next(shlex.split(row) for row in recipe.splitlines() if " -o ffmpeg_g " in row)
    replace_registration(line, archive, registration)
    line[line.index("ffmpeg_g")] = str(target)
    subprocess.run(line, cwd=build, check=True)

def audio(exe, opt, samples, fmt):
    data = b"".join((i % 30001).to_bytes(2, "little") for i in range(samples))
    cmd = [exe, "-v", "error", "-f", "s16le", "-ar", "48000", "-ch_layout", "mono", "-i", "pipe:0",
           "-c:a", "copy", "-bsf:a", "pcm_rechunk=" + opt, "-f", fmt, "pipe:1"]
    p = subprocess.run(cmd, input=data, capture_output=True, timeout=20)
    assert p.returncode == 0, p.stderr
    return p.stdout

def packets(text):
    return [list(map(int, row.decode().split(",")[1:5])) for row in text.splitlines() if not row.startswith(b"#")]

def public_trace(build, archive, dest, san, args, registration=None):
    link = client_link(build)
    link[link.index("ffprobe_g")] = str(dest)
    if archive:
        replace_registration(link, archive, registration)
    subprocess.run([link[0], *san, "-I.", "-Isrc", HERE / "client.c",
                    *["-Wl,--wrap=" + sym for sym in WRAPPED], *link[1:]], cwd=build, check=True)
    return subprocess.check_output([dest, *map(str, args)], text=True).splitlines()

def grade(build, work, core, compiler, cc, san, local):
    result = {}
    for label, (module, before, after) in CHANGES.items():
        stage = work / label
        stage.mkdir(parents=True, exist_ok=True)
        time_module = os.path.relpath(PORT / "avutil/time/time.vive", stage)
        for filename in ("policy.vive", "filter.vive"):
            source = (HERE / filename).read_text()
            if filename == module:
                assert source.count(before) == 1
                source = source.replace(before, after)
            (stage / filename).write_text(source.replace("../../avutil/time/time.vive", time_module))
        archive = library(stage / "link", core, cc, compiler, san, stage, local_exports=local)
        registration = local_registration(build, archive) if local else None
        mutant = stage / "ffmpeg"
        if label in ("round", "pad"):
            relink(build, archive, mutant, registration)
        programs = (build / "ffmpeg", mutant)
        if label == "pad":
            base, changed = [audio(exe, "n=4:p=1", 3, "s16le") for exe in programs]
            assert base[:-2] == changed[:-2] and base[-2:] == b"\0\0" and changed[-2:] == b"\x11\x11"
            result[label] = {"actual_last_bytes": [base[-2:].hex(), changed[-2:].hex()]}
        elif label == "round":
            options, samples = "r=30000/1001:p=0", 12000
            original, changed = [packets(audio(exe, options, samples, "framecrc")) for exe in programs]
            assert original != changed
            raw, altered = [audio(exe, options, samples, "s16le") for exe in programs]
            assert raw == altered and len(raw) == samples * 2
            result[label] = {"baseline_first_packets": original[:5], "changed_first_packets": changed[:5],
                             "preserved_pcm_bytes": samples * 2}
        elif label == "pts":
            args = [*setup(), send(1, 48, 100, 7), "R", "R", "R", "X"]
            baseline = public_trace(build, None, stage / "client-original", san, args)
            modified = public_trace(build, archive, stage / "client-changed", san, args, registration)
            original = [r.split("\t")[1:4] for r in baseline if r.startswith("P\t")]
            changed = [r.split("\t")[1:4] for r in modified if r.startswith("P\t")]
            assert [r[0] for r in original] == ["100", "104", "108"]
            assert [r[0] for r in changed] == ["100", "109", "118"]
            assert [r[1:] for r in original] == [r[1:] for r in changed]
            result[label] = {"public_pts_dts_duration": [original, changed]}
        else:
            args = [*setup(channels=1), send(1, 2), "H", "X", "T", "U"]
            original = public_trace(build, None, stage / "client-original", san, args)
            changed = public_trace(build, archive, stage / "client-changed", san, args, registration)
            assert "R\t-11\t0" in original and not any(r.startswith("P\t") for r in original)
            packet, = [r.split("\t") for r in changed if r.startswith("P\t")]
            assert "R\t0\t0" in changed and bytes.fromhex(packet[15]) == bytes([29,42]) + bytes(6)
            result[label] = {"stock_and_checked_receive": -11, "changed_receive": 0,
                             "changed_packet": packet[15], "changed_duration": int(packet[3])}
    path = work / "abandoned.vive"
    text = (HERE / "filter.vive").read_text().replace("import policy.vive",
           "import " + os.path.relpath(HERE / "policy.vive", work))
    path.write_text(text.replace("abandon: call discard item -> report report", "abandon: jump report"))
    refused = subprocess.run([compiler, "export", path, "rechunk_filter", "vive_rechunk_filter",
                              "--trust-foreign-module", path], capture_output=True, text=True)
    diagnostic = refused.stderr.strip().split(": ", 1)[-1]
    assert refused.returncode == 1 and "different ownership states for 'item' at join" in diagnostic
    result["abandoned_packet"] = {"exit": refused.returncode, "diagnostic": diagnostic}
    return result

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("build", "work", "core", "native", "report"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--cc", required=True)
    p.add_argument("--sanitize", action="store_true")
    p.add_argument("--external-exports", dest="local", action="store_false")
    a = p.parse_args()
    result = grade(a.build.resolve(), a.work.resolve(), a.core.resolve(), a.native.resolve(), a.cc,
                   SAN if a.sanitize else [], a.local)
    a.report.write_text(json.dumps(result, indent=2) + "\n")
    print(result)
