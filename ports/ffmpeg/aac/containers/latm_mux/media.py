"""Check real AAC, ALS and incoming LATM streams through FFmpeg's registered muxer."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
from aac.containers.latm_mux.check import client
from aac.containers.latm_mux.wire import frames, als_units


def ff(build, args, data=None, *, check=True):
    return subprocess.run([build / "ffmpeg", "-hide_banner", "-v", "error", "-nostdin", "-xerror", *args],
                          input=data, capture_output=True, check=check)


def latm(build, inputs, interval, data=None):
    return ff(build, [*inputs, "-map", "0:a:0", "-c:a", "copy", "-smc-interval", str(interval),
                      "-f", "latm", "pipe:1"], data).stdout


def pcm(build, inputs, data=None, *, check=True):
    return ff(build, [*inputs, "-map", "0:a:0", "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"], data, check=check)


def check_media(builds, samples, tmp):
    original, native, checked = builds
    wires = decoded = 0
    recordings = ("al04_44.mp4", "al06_44.mp4", "al18_44.mp4", "al22_chCfg0PCE_44.mp4")
    for file in recordings:
        path = samples / "aac" / file
        adts = ff(original, ["-i", path, "-map", "0:a:0", "-c:a", "copy", "-f", "adts", "pipe:1"]).stdout
        expected_pcm = pcm(original, ["-f", "aac", "-i", "pipe:0"], adts).stdout
        if not expected_pcm:
            raise ValueError(f"{file} did not produce PCM")
        for inputs, inp in ((["-i", path], None), (["-f", "aac", "-i", "pipe:0"], adts)):
            for interval in (1, 2, 20, 65535):
                a, b, c = [latm(build, inputs, interval, inp) for build in builds]
                if not a or not a == b == c:
                    raise ValueError(f"{file}: real LATM output differs (interval {interval})")
                for i, element in enumerate(frames(c)):
                    if bool(element[0] & 128) != bool(i % interval):
                        raise ValueError(f"{file} frame {i} has incorrect configuration flag")
                wires += 1
                if interval == 20:
                    if pcm(checked, ["-f", "loas", "-i", "pipe:0"], c).stdout != expected_pcm:
                        raise ValueError(f"{file}: original AAC and remuxed LATM decoded differently")
                    decoded += 1
    print(f"{wires} MP4/file and ADTS/pipe remuxes match, {decoded} whole-stream decoded PCM comparisons match")

    for name in ("latm_000000001180bc60.mpg", "latm_stereo_to_51.ts"):
        path = samples / "aac" / name
        src = latm(original, ["-i", path], 20)
        for build in (native, checked):
            if latm(build, ["-i", path], 20) != src or latm(build, ["-f", "loas", "-i", "pipe:0"], 20, src) != src:
                raise ValueError(f"{name} LATM passthrough changed compressed bytes")
    print("two MPEG-TS and raw LOAS paths preserve incoming LATM packets")

    source = samples / "lossless-audio/als_01_2ch48k16b.mp4"
    clip = tmp / "als.mp4"
    splitter = client(native, tmp / "als-prefix", Path(__file__).with_name("als.c"))
    prefix = subprocess.check_output([splitter, source, clip])
    if len(prefix.splitlines()) != 4:
        raise ValueError("failed to repacketize the four source ALS frames")
    decoded = pcm(native, ["-i", clip]).stdout
    if not decoded or not pcm(native, ["-i", source]).stdout.startswith(decoded):
        raise ValueError("repacketized ALS audio changed")
    a, b, c = [latm(build, ["-i", clip], 20) for build in builds]
    if a == b or b != c:
        raise ValueError("corrected ALS muxers disagree or retained the original truncated configuration")
    probe = subprocess.check_output([native / "ffprobe", "-v", "error", "-show_data",
                                     "-show_entries", "stream=extradata", "-of", "json", clip])
    dump = json.loads(probe)["streams"][0]["extradata"]
    config = bytes.fromhex(" ".join(line.split(": ", 1)[1].split("  ", 1)[0]
                                    for line in dump.splitlines() if line))
    units = list(als_units(c, len(config)))
    expected_sizes = [int(line.split()[0]) for line in prefix.splitlines()]
    if ([len(data) for _, _, data in units] != expected_sizes or
            [fresh for fresh, _, _ in units] != [True, False, False, False] or
            any(asc != config for _, asc, _ in units)):
        raise ValueError("ALS configuration or compressed frame layout changed")
    blocks = [units[0][1], *(data for _, _, data in units)]
    recovered = b"".join(len(data).to_bytes(4, "big") + data for data in blocks)
    if subprocess.check_output([splitter, "--decode"], input=recovered) != decoded:
        raise ValueError("ALS samples decoded from the wire differ from the original recording")
    failures = [ff(build, ["-i", source, "-c:a", "copy", "-f", "latm", "pipe:1"], check=False) for build in builds]
    if any(r.returncode == 0 or r.stdout or b"larger than maximum" not in r.stderr for r in failures):
        raise ValueError("oversized original ALS packet was not refused")
    playback = [pcm(build, ["-f", "loas", "-i", "pipe:0"], c, check=False) for build in builds]
    if len({(r.returncode, r.stdout) for r in playback}) != 1:
        raise ValueError("ALS-in-LATM playback differs between builds")
    print(f"four real ALS frames: {len(c)} LOAS bytes, {len(decoded)} independently decoded PCM bytes; "
          f"upstream AAC-LATM playback exit {playback[0].returncode}")

    targets = ("fate-lavf-fate-latm", "fate-aac-latm_000000001180bc60",
               "fate-aac-latm_stereo_to_51", "fate-mpeg4-als-conformance-01")
    for build in (native, checked):
        subprocess.run(["make", "-j", f"SAMPLES={samples}", *targets], cwd=build, check=True,
                       stdout=subprocess.DEVNULL)
        for target in targets:
            rep = build / "tests/data/fate" / (target.removeprefix("fate-") + ".rep")
            if rep.read_text().split(":")[:2] != [target.removeprefix("fate-"), "0"]:
                raise ValueError(f"{target}: no matching upstream FATE report")
    print("official LATM mux, two AAC-LATM decoder and ALS decoder FATE references passed in both builds")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "corrected_native", "checked", "samples"):
        p.add_argument(name, type=Path)
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as work:
        check_media([d.resolve() for d in (a.stock, a.corrected_native, a.checked)], a.samples.resolve(), Path(work))
