"""Compare registered loudness normalization, both passes, timestamps and statistics."""
from pathlib import Path
import argparse
import json
import math
import re
import struct
import subprocess
import tempfile

from avfilter.linked_tests import compare_linked_output

LINEAR = "I=-18:LRA=9:TP=-1:measured_I=-24:measured_LRA=5:measured_TP=-10:measured_thresh=-40"
JSON_STATS = re.compile(rb'\{\s*"input_i"[^{}]*?\n\}')
SUMMARY = re.compile(rb'Input Integrated:[^\n]*\n.*?Target Offset:[^\n]*', re.S)


def signal(rate, channels, count, flavor):
    data = bytearray(8 * channels * count)
    for n in range(count):
        for ch in range(channels):
            t = n / rate
            level = (.004, .018, .36, .09)[(n * 9 // rate + ch) % 4]
            value = level * (math.sin(t * (1631 + ch * 211)) + .31 * math.cos(t * (413 + ch * 69)))
            if flavor == "pulses" and ((n * 7 // rate + ch) % 6 == 3 or n % 1151 in (113, 114, 115)):
                value = 1.5 * math.sin(t * (307 + ch)) + .7
            if flavor == "quiet" and n < 3 * rate:
                value *= .00001
            if flavor == "silence":
                value = 0.
            struct.pack_into("<d", data, 8 * (channels * n + ch), value)
    return bytes(data)


def render(exe, data, rate, channels, graph, output="f64le", *, convert=True):
    return subprocess.run([exe, "-nostdin", "-v", "info", "-copyts", "-filter_threads", "1",
                           *([] if convert else ["-noauto_conversion_filters"]),
                           "-f", "f64le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0",
                           "-af", graph, "-c:a", "pcm_f64le", "-enc_time_base", "filter", "-f", output, "pipe:1"],
                          input=data, capture_output=True)


def compare(stock, candidate, data, rate, channels, graph, fmt):
    pair = [render(exe, data, rate, channels, graph, fmt) for exe in (stock, candidate)]
    for r in pair:
        if r.returncode:
            raise RuntimeError(f"{graph}: {r.stderr.decode()[-2000:]}")
    expected, actual = (r.stdout for r in pair)
    if expected != actual:
        idx = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b), min(len(expected), len(actual)))
        at = idx & ~7
        raise ValueError(f"{graph}, {fmt}, offset {idx} of {len(expected)}/{len(actual)} bytes: "
                         f"{expected[at:at+8].hex()} vs {actual[at:at+8].hex()}")
    reports = [JSON_STATS.findall(r.stderr) for r in pair]
    if not reports[0] or reports[0] != reports[1]:
        raise ValueError(f"{graph}: JSON reports differ: {reports}")
    return actual, json.loads(reports[0][-1])


def check(stock, candidate):
    nresults = frames = reports = 0
    cases = (
        (44100, 2, 13907, "ordinary", LINEAR + ":offset=-10", "linear"),
        (48000, 1, 27361, "ordinary", "I=-23:LRA=6:TP=-5:dual_mono=1", "linear"),
        (48000, 2, 563, "silence", "I=-20:TP=-2", "linear"),
        (48000, 2, 164181, "pulses", "I=-18:LRA=4:TP=-8:linear=0", "dynamic"),
        (32000, 1, 167315, "quiet", "I=-22:TP=-6:measured_thresh=-38:measured_I=-43:dual_mono=1", "dynamic"),
        (192000, 3, 611117, "ordinary", "I=-24:LRA=2:TP=-5:measured_LRA=9:measured_I=-34:measured_TP=-3:measured_thresh=-47", "dynamic"),
    )
    for rate, channels, count, flavor, settings, mode in cases:
        data = signal(rate, channels, count, flavor)
        graph = f"asetnsamples=n=917:p=0,asetpts=PTS+71,loudnorm={settings}:print_format=json"
        for dest in ("f64le", "framecrc"):
            out, report = compare(stock, candidate, data, rate, channels, graph, dest)
            if report["normalization_type"] != mode:
                raise ValueError(f"{graph} selected {report['normalization_type']}")
            nresults += 1
            reports += 1
            if dest == "framecrc":
                frames += sum(line.startswith(b"0,") for line in out.splitlines())
            elif settings.startswith(LINEAR):
                if len(out) != len(data):
                    raise ValueError("linear normalization changed the sample count")
                for i in (153, 1107, 2767):
                    raw = struct.unpack_from("<d", data, 8 * i)[0]
                    amplified = struct.unpack_from("<d", out, 8 * i)[0]
                    if not math.isclose(amplified, raw * 10**.3, rel_tol=2e-15):
                        raise ValueError("the measured second pass applied the wrong gain")
    # A timestamp discontinuity crosses the 30-entry first-window PTS queue.
    discontinuous = signal(48000, 1, 175619, "pulses")
    graph = ("asetnsamples=n=917:p=0,asettb=1/90000,asetpts=PTS+if(gte(N\\,149117)\\,4500\\,0),"
             "loudnorm=I=-24:linear=0:print_format=json")
    output, _ = compare(stock, candidate, discontinuous, 48000, 1, graph, "framecrc")
    frames += sum(line.startswith(b"0,") for line in output.splitlines())
    nresults += 1
    reports += 1
    empty = [render(exe, b"", 48000, 1, "loudnorm=print_format=json") for exe in (stock, candidate)]
    if empty[0].returncode != empty[1].returncode or any(r.stdout for r in empty) or (
            JSON_STATS.findall(empty[0].stderr) != JSON_STATS.findall(empty[1].stderr)):
        raise ValueError("empty-input drain or report differed")
    data = signal(48000, 1, 31405, "ordinary")
    with tempfile.TemporaryDirectory() as tmp:
        for mode, pattern in (("json", JSON_STATS), ("summary", SUMMARY)):
            observations = []
            for name, exe in (("stock", stock), ("checked", candidate)):
                path = Path(tmp) / (name+"-"+mode)
                run = render(exe, data, 48000, 1, "loudnorm="+LINEAR+f":print_format={mode}:stats_file={path}", "null")
                run.check_returncode()
                payload = path.read_bytes()
                match = pattern.findall(run.stderr)[-1]
                if payload.rstrip() != match.rstrip():
                    raise ValueError(f"{mode} file differs from its log")
                observations.append(payload)
            if observations[0] != observations[1]:
                raise ValueError(f"{mode} stats files differ")
            reports += 1
        stdout = [render(exe, data, 48000, 1, "loudnorm="+LINEAR+":print_format=json:stats_file=-", "null")
                  for exe in (stock, candidate)]
        if any(r.returncode for r in stdout) or not JSON_STATS.search(stdout[0].stdout) or stdout[0].stdout != stdout[1].stdout:
            raise ValueError("stdout statistics differ")
        reports += 1
        missing = Path(tmp) / "missing/stats"
        pair = [render(exe, data, 48000, 1, f"loudnorm=print_format=json:stats_file={missing}") for exe in (stock, candidate)]
        if any(r.returncode or b"Could not open stats file" not in r.stderr for r in pair) or pair[0].stdout != pair[1].stdout:
            raise ValueError("output differed after the statistics destination could not open")
    for args, convert, error in (("stats_file=-", True, "print_format not specified"),
                                ("I=-1", True, "range"), ("linear=0", False, "common format")):
        pair = [render(exe, data, 48000, 1, "loudnorm="+args, convert=convert) for exe in (stock, candidate)]
        if not pair[0].returncode or pair[0].returncode != pair[1].returncode or any(r.stdout or error.encode() not in r.stderr for r in pair):
            raise ValueError(f"unexpected refusal for {args}: {[r.stderr.decode()[-250:] for r in pair]}")
    compare_linked_output(stock, candidate, Path(__file__).with_name("rounding.c"), 4 * 521 * 8)
    print(f"loudnorm: {nresults} matching PCM/framecrc outputs, {frames} frame timestamps, "
          f"{reports} statistics observations, three refusals and four held-frame rounding modes")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("candidate", type=Path)
    args = cli.parse_args()
    check(args.stock, args.candidate)
