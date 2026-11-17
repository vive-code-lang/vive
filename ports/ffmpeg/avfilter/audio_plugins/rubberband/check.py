"""Compare the registered FFmpeg Rubber Band filter using seeded interleaved PCM."""
import argparse
from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import shlex
import struct
import subprocess

from .build import ROOTS


@dataclass(frozen=True)
class Case:
    name: str
    options: str = ""
    samples: int = 20003
    channels: int = 1
    rate: int = 48000
    packet: int = 257
    before: str = ""
    after: str = ""
    commands: str = ""
    seed: int = 0x52B4D


def required_samples(work, cc):
    src = work / "required.c"
    src.write_text('#include <stdio.h>\n#include <rubberband/rubberband-c.h>\n'
                   'int main(void) { RubberBandState s = rubberband_new(48000, 1, '
                   'RubberBandOptionProcessRealTime, 1., 1.); if (!s) return 1; '
                   'printf("%u\\n", rubberband_get_samples_required(s)); rubberband_delete(s); return 0; }\n')
    flags = shlex.split(subprocess.check_output(["pkg-config", "--cflags", "--libs", "rubberband"], text=True))
    exe = work / "required"
    subprocess.run([cc, "-std=c11", "-O2", src, *flags, "-o", exe], check=True)
    return int(subprocess.check_output([exe], text=True))


def cases(block):
    quality = "transients=smooth:detector=soft:phase=independent:window=long:smoothing=on:formant=preserved:pitchq=quality:channels=together"
    explicit = "transients=crisp:detector=compound:phase=laminar:window=standard:smoothing=off:formant=shifted:pitchq=speed:channels=apart"
    yield Case("default")
    yield Case("explicit-default", explicit)
    yield Case("faster", "tempo=1.5")
    yield Case("slower", "tempo=0.625")
    yield Case("raised-pitch", "pitch=1.75")
    yield Case("linked-stereo", "tempo=1.25:pitch=0.75:" + quality, channels=2, samples=21497, packet=153)
    yield Case("three-planes", "tempo=.875:pitch=1.125:transients=mixed:detector=percussive:window=short:pitchq=consistency",
               channels=3, rate=32000, samples=15749, packet=97)
    yield Case("numeric-sdk-flags", "tempo=1.375:pitch=0.875:transients=536870912", rate=32000, samples=14003)
    for n in (0, 1, block - 1, block, block + 1, 3 * block, 3 * block + 1):
        yield Case(f"eof-{n}", samples=n, packet=block)
    yield Case("clock-origin-zero", rate=32000, samples=12479, packet=89, before="asettb=1/1000,asetpts=PTS")
    yield Case("clock-origin-plus37", rate=32000, samples=12479, packet=89, before="asettb=1/1000,asetpts=PTS+37")
    yield Case("fractional-timebase", "tempo=.875", rate=44101, samples=17111, packet=129,
               before="asettb=1/1001,asetpts=PTS-47")
    yield Case("input-discontinuity", before="asetpts='if(gte(N,4096),PTS+2048,PTS)'")
    yield Case("downstream-trim", "tempo=.75:pitch=1.125", samples=17091, packet=193, after="atrim=end_sample=3079")
    yield Case("commands", commands="0.05 rubberband@fx tempo 1.625;0.12 rubberband@fx pitch .75;0.21 rubberband@fx tempo .875")
    yield Case("refused-commands", commands="0.05 rubberband@fx tempo .001;0.12 rubberband@fx window short;0.2 rubberband@fx unknown 7")
    yield Case("low-tempo", "tempo=.01", rate=8000, samples=1025, packet=113)
    yield Case("high-tempo", "tempo=100", rate=8000, samples=2051, packet=137)
    yield Case("low-pitch", "pitch=.01", rate=8000, samples=1025, packet=41)
    yield Case("high-pitch", "pitch=100", rate=8000, samples=2049, packet=71)
    yield Case("held-mixed", "tempo=.9375:pitch=1.1875:formant=preserved:pitchq=consistency", rate=28111,
               channels=2, samples=11173, packet=181, seed=0x86F1)
    yield Case("held-commands", "pitch=.8125:window=short", rate=24000, channels=2, samples=9563, packet=67,
               commands="0.082 rubberband@fx pitch 1.375;0.173 rubberband@fx tempo 1.25", seed=0x47A2)


def samples(case):
    data = bytearray(case.samples * case.channels * 4)
    rng = case.seed
    at = 0
    for i in range(case.samples):
        for lane in range(case.channels):
            rng = (1664525 * rng + 1013904223) & 0xffffffff
            noise = ((rng >> 16) - 32768) / 262144
            tone = (abs(((i * (3 + lane) + lane * 17) % 192) - 96) - 48) / 128
            impulse = .375 if (i + 37 * lane) % 601 == 0 else 0
            struct.pack_into("<f", data, at, noise + tone + impulse)
            at += 4
    return data


def graph(case):
    chain = [f"asetnsamples=n={case.packet}:p=0"]
    if case.before:
        chain.append(case.before)
    if case.commands:
        chain.append(f"asendcmd=c='{case.commands}'")
    chain.append("rubberband@fx" + ("=" + case.options if case.options else ""))
    if case.after:
        chain.append(case.after)
    return "[0:a]" + ",".join(chain) + "[out]"


def render(exe, data, case, crc, auto=True):
    cmd = [exe, "-nostdin", "-hide_banner", "-loglevel", "debug" if case.commands else "warning",
           "-copyts", "-f", "f32le", "-ar", str(case.rate), "-ac", str(case.channels), "-i", data]
    if not auto:
        cmd.append("-noauto_conversion_filters")
    cmd += ["-filter_complex", graph(case), "-map", "[out]", "-avoid_negative_ts", "disabled",
            "-c:a", "pcm_f32le", "-f", "framecrc" if crc else "f32le", "pipe:1"]
    return subprocess.run(cmd, capture_output=True)


def same(a, b, name):
    if a != b:
        if isinstance(a, bytes):
            i = next((i for i, (x,y) in enumerate(zip(a,b)) if x != y), min(len(a),len(b)))
            raise AssertionError(f"{name}: mismatch at byte {i} of {len(a)}/{len(b)} "
                                 f"{a[i:i+8].hex()}/{b[i:i+8].hex()}")
        raise AssertionError(f"{name}: {a!r} vs {b!r}")


def imports(exe):
    obj = exe.parent / "libavfilter/af_rubberband.o"
    names = subprocess.check_output(["nm", "-u", obj], text=True).splitlines()
    return sorted(n for l in names if l.split() and (n := l.split()[-1].lstrip("_")).startswith("vive_rubberband_"))


def check(stock, selected, work, cc):
    work.mkdir(parents=True, exist_ok=True)
    block = required_samples(work, cc)
    assert block > 1
    roots = sorted("vive_" + n for group in ROOTS.values() for n in group)
    same([], imports(stock), "stock object")
    same(roots, imports(selected), "checked object")
    help_text = [subprocess.run([exe, "-hide_banner", "-h", "filter=rubberband"], check=True,
                                capture_output=True).stdout for exe in (stock, selected)]
    same(*help_text, "public filter help")
    data = work / "input.f32"
    receipt = {"initial_demand": block, "checked_imports": roots, "cases": [], "refusals": []}
    outputs = {}
    times = {}
    for case in cases(block):
        data.write_bytes(samples(case))
        row = {"case": case.name, "input_frames": case.samples, "channels": case.channels}
        for crc in (False, True):
            a, b = [render(exe, data, case, crc) for exe in (stock, selected)]
            if a.returncode or b.returncode:
                raise RuntimeError(f"{case.name}: {a.returncode}/{b.returncode}\n" + (a.stderr + b.stderr).decode()[-2400:])
            same(a.stdout, b.stdout, f"{case.name} {'FRAMECRC' if crc else 'F32LE'}")
            if crc:
                records = [s.split(b",") for s in b.stdout.splitlines() if s.startswith(b"0,")]
                assert sum(int(r[4]) for r in records) == row["pcm_bytes"], case.name
                times[case.name] = [int(r[2]) for r in records]
                row["output_frames"] = len(records)
                row["first_pts"] = times[case.name][0] if records else None
                row["last_pts"] = times[case.name][-1] if records else None
            else:
                outputs[case.name] = b.stdout
                row["pcm_bytes"] = len(b.stdout)
                if case.commands:
                    pattern = rb"Command reply for command #\d+: ret:(.*?) res:"
                    left, right = re.findall(pattern, a.stderr), re.findall(pattern, b.stderr)
                    same(left, right, case.name + " command results")
                    assert len(right) == len(case.commands.split(";")), (case.name, right)
                    row["commands"] = [x.decode() for x in right]
        receipt["cases"].append(row)
    same(outputs["default"], outputs["explicit-default"], "default option aliases")
    assert len(outputs["slower"]) > len(outputs["default"]) > len(outputs["faster"])
    assert outputs["default"] != outputs["raised-pitch"] and outputs["default"] != outputs["commands"]
    same(outputs["default"], outputs["refused-commands"], "failed commands preserve time and pitch")
    same(outputs["clock-origin-zero"], outputs["clock-origin-plus37"], "origin-independent samples")
    same([p + 1184 for p in times["clock-origin-zero"]], times["clock-origin-plus37"], "37-ms shift at 32 kHz")
    assert len(outputs["downstream-trim"]) == 3079 * 4
    errors = (("tempo=0", "out of range"), ("tempo=101", "out of range"), ("pitch=-1", "out of range"),
              ("pitch=nan", "Unable to parse"), ("window=unrecognised", "Unable to parse"),
              ("detector=2147483648", "out of range"), ("transients=-1", "out of range"))
    for options, reason in (*errors, ("", "conversion")):
        case = Case("refusal", options, samples=129)
        data.write_bytes(samples(case))
        a, b = [render(exe, data, case, False, auto=bool(options)) for exe in (stock, selected)]
        assert a.returncode and a.returncode == b.returncode and a.stdout == b.stdout, (options,a.returncode,b.returncode)
        assert reason.encode() in a.stderr and reason.encode() in b.stderr, (options,a.stderr,b.stderr)
        receipt["refusals"].append({"options": options or "packed f32 / automatic conversion disabled",
                                    "exit": b.returncode})
    (work / "qualification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"{len(receipt['cases'])} equal F32LE/FRAMECRC pairs, "
          f"{sum(r['pcm_bytes'] for r in receipt['cases'])} PCM bytes, "
          f"{sum(r['output_frames'] for r in receipt['cases'])} frame records, "
          f"{len(receipt['refusals'])} matching refusals, {len(roots)} registered checked imports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("selected", type=Path)
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    args = parser.parse_args()
    check(args.stock.resolve(), args.selected.resolve(), args.work.resolve(), args.cc)
