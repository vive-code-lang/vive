"""Prepare and time the baseline, reusable-shell CLI and pinned stock ffprobe."""
import argparse
from collections import Counter
import itertools
import json
import os
from pathlib import Path
import platform
import random
import shlex
import statistics
import subprocess
import sys
from time import perf_counter_ns

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PORT))
sys.path.insert(0, str(PORT / "upstream"))
from packet_probe.build import DEFAULT_BUILD, HERE, NATIVE, ROOT, build
from packet_probe.check import FIELDS
from flac_check import signal
from reference import REVISION
from y4m_check import planes

BASELINE = "3968d9f9e7053080237a88431ff74f8d5a428422"
MODES = ("stock", "baseline", "reuse")
CASES = {"flac": ("long.flac", []), "mux": ("long.mkv", []), "mux_audio": ("long.mkv", ["-select_streams", "1"])}


def make_command(build_dir, target, dependency):
    lines = subprocess.check_output(["make", "-snW", dependency, "V=1", target], cwd=build_dir, text=True).splitlines()
    command, = [shlex.split(line) for line in lines if f" -o {target} " in line]
    return command


def stock_trace(build_dir, work):
    obj, calls = work / "stock-ffprobe.o", work / "stock-calls.o"
    command = make_command(build_dir, "fftools/ffprobe.o", "fftools/ffprobe.c")
    command[command.index("fftools/ffprobe.c")] = str((build_dir / "src/fftools/ffprobe.c").resolve())
    for flag, value in (("-o", obj), ("-MF", work / "stock-ffprobe.d"), ("-MT", obj)):
        if flag in command:
            command[command.index(flag) + 1] = str(value)
    command[1:1] = ["-Dav_packet_alloc=count_packet_alloc", "-Dav_packet_free=count_packet_free",
                    "-Dav_packet_unref=count_packet_unref", "-Dav_read_frame=count_read_frame"]
    subprocess.run(command, cwd=build_dir, check=True)
    subprocess.run([command[0], "-std=c11", "-O2", "-I", build_dir, "-I", (build_dir / "src").resolve(),
                    "-c", HERE / "stock_calls.c", "-o", calls], check=True)
    link = make_command(build_dir, "ffprobe_g", "libavformat/libavformat.a")
    i = link.index("fftools/ffprobe.o")
    link[i:i+1] = [str(obj), str(calls)]
    exe = work / "stock-trace"
    link[link.index("ffprobe_g")] = str(exe)
    subprocess.run(link, cwd=build_dir, check=True)


def fixtures(work, ffmpeg, packets):
    rate, block = 16000, 64
    samples = packets * block
    audio = signal("correlated", 2, rate, rate)
    pcm = work / "long.s16le"
    pcm.write_bytes((audio * ((samples + rate - 1) // rate))[:samples*4])
    video = work / "long.yuv"
    period = b"".join(planes(32, 32, i) for i in range(25))
    n = (samples * 25 + rate - 1) // rate
    video.write_bytes((period * ((n + 24) // 25))[:n*32*32*3//2])
    common = [ffmpeg, "-nostdin", "-y", "-v", "error", "-xerror", "-threads", "1"]
    flags = ["-threads", "1", "-fflags", "+bitexact", "-flags", "+bitexact"]
    subprocess.run([*common, "-f", "s16le", "-ac", "2", "-ar", str(rate), "-i", pcm, "-c:a", "flac",
                    "-frame_size", str(block), *flags, work / "long.flac"], check=True)
    subprocess.run([*common, "-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", "32x32", "-framerate", "25", "-i", video,
                    "-i", work / "long.flac", "-map", "0:v", "-map", "1:a", "-c:v", "mpeg4", "-q:v", "4", "-bf", "2",
                    "-g", "25", "-c:a", "copy", *flags, work / "long.mkv"], check=True)
    return dict(audio_packets=packets, samples_per_audio_packet=block, sample_rate=rate, channels=2,
                video_frames=n, frame_rate=25, pixel_format="32x32 yuv420p")


def invocation(work, stock, mode, case, trace=False):
    file, selection = CASES[case]
    exe = (stock / "ffprobe") if mode == "stock" and not trace else work / (mode + ("-trace" if trace else ""))
    fmt = "json=compact=1" if mode == "stock" else "json"
    args = [str(exe), "-v", "error", "-show_packets", "-of", fmt, *selection]
    if mode == "stock":
        args += ["-show_entries", "packet=" + ",".join(FIELDS) + ":packet_side_data=:packet_tags="]
    return [*args, str(work / file)]


def counted(work, stock, mode, case, expected):
    p = subprocess.run(invocation(work, stock, mode, case, True), env={**os.environ, "VIVE_PACKET_TRACE": "1"},
                       capture_output=True, check=True)
    assert json.loads(p.stdout) == expected, (mode, case, "instrumented output")
    if mode == "stock":
        row, = [line for line in p.stderr.splitlines() if line.startswith(b"STOCK_PACKET ")]
        allocated, freed, read, unref, nonempty_unref, eof = map(int, row.split()[1:])
    else:
        counts = Counter(tuple(line.split()[1:3]) for line in p.stderr.splitlines() if line.startswith(b"VIVE_PACKET "))
        allocated, freed, read, unref, eof = (counts[a, b"packet"] for a in (b"acquire", b"release", b"read", b"unref", b"eof"))
        nonempty_unref = unref
        if mode == "reuse":
            assert counts[b"buffer_unref", b"packet"] == read and not counts[b"dirty", b"packet"]
    assert allocated == freed == (read + 1 if mode == "baseline" else 1) and eof == 1
    assert nonempty_unref == (0 if mode == "baseline" else read)
    assert unref == nonempty_unref + int(mode == "stock")
    return dict(shell_allocations=allocated, shell_frees=freed, successful_reads=read, explicit_unref_calls=unref,
                populated_unref_calls=nonempty_unref, eof=eof)


def prepare(work, stock, native, packets):
    work.mkdir(parents=True, exist_ok=True)
    previous = work / "baseline-source"
    previous.mkdir(exist_ok=True)
    for name in ("probe.vive", "demux.vive", "host.c"):
        (previous / name).write_bytes(subprocess.check_output(["git", "show", f"{BASELINE}:ports/ffmpeg/packet_probe/{name}"],
                                                              cwd=ROOT))
    for mode, source in (("baseline", previous), ("reuse", HERE)):
        build(work / mode, stock, native, source_dir=source)
        build(work / (mode + "-trace"), stock, native, test_hooks=True, source_dir=source)
    stock_trace(stock, work)
    fixture = fixtures(work, stock / "ffmpeg", packets)
    cases = {}
    for case, (file, _) in CASES.items():
        sizes, counts = {}, {}
        for mode in MODES:
            data = subprocess.check_output(invocation(work, stock, mode, case))
            sizes[mode] = len(data)
            actual = json.loads(data)
            if mode == "stock":
                expected = actual
                assert set(expected) == {"packets"} and all(set(p) <= set(FIELDS) for p in expected["packets"]), case
            else:
                assert actual == expected, (case, mode)
            counts[mode] = counted(work, stock, mode, case, expected)
        n = len(expected["packets"])
        assert n >= packets and counts["baseline"]["successful_reads"] == counts["reuse"]["successful_reads"]
        if case == "mux_audio":
            # ffprobe discards unselected streams in libavformat; Vive applies the filter itself.
            assert n <= counts["stock"]["successful_reads"] <= counts["reuse"]["successful_reads"]
        else:
            assert n == counts["stock"]["successful_reads"] == counts["reuse"]["successful_reads"]
        cases[case] = dict(input_bytes=(work / file).stat().st_size, rows=n, json_bytes=sizes, caller_packet_calls=counts)
    cpu = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"], text=True).strip() if sys.platform == "darwin" else platform.processor()
    compiler = str(native.relative_to(ROOT)) if native.is_relative_to(ROOT) else str(native)
    info = dict(ffmpeg_revision=REVISION, baseline_revision=BASELINE, stock_build=str(stock), native_compiler=compiler,
                vive_host_optimization="-O2", stock_cli="original pinned executable, compact JSON",
                fixture=fixture, cases=cases, machine=platform.machine(), cpu=cpu, system=platform.platform())
    (work / "prepared.json").write_text(json.dumps(info, indent=2) + "\n")
    return info


def measure(work, blocks, output):
    info = json.loads((work / "prepared.json").read_text())
    stock = Path(info["stock_build"])
    if blocks < 6 or blocks % 6:
        raise ValueError("blocks must be a positive multiple of six")
    commands = {(case, mode): invocation(work, stock, mode, case) for case in CASES for mode in MODES}

    def timed(case, mode):
        start = perf_counter_ns()
        subprocess.run(commands[case, mode], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, check=True)
        return perf_counter_ns() - start

    for case, mode in commands:
        timed(case, mode)
    rng = random.Random(9639)
    raw = []
    for batch in range(blocks // 6):
        orders = {case: list(itertools.permutations(MODES)) for case in CASES}
        for order in orders.values():
            rng.shuffle(order)
        for i in range(6):
            cases = list(CASES)
            rng.shuffle(cases)
            for case in cases:
                order = orders[case][i]
                raw.append(dict(block=6*batch+i+1, case=case, order=list(order),
                                ns={mode: timed(case, mode) for mode in order}))
    for case in CASES:
        times = [row["ns"] for row in raw if row["case"] == case]
        ratios = {}
        for other in ("baseline", "stock"):
            pairs = [t["reuse"] / t[other] for t in times]
            q1, _, q3 = statistics.quantiles(pairs, n=4, method="inclusive")
            ratios["reuse_over_" + other] = dict(median=statistics.median(pairs), q1=q1, q3=q3)
        info["cases"][case]["median_ms"] = {m: statistics.median(t[m] for t in times) / 1e6 for m in MODES}
        info["cases"][case]["paired_ratios"] = ratios
    info.update(blocks=blocks, warmups_per_case_mode=1, field_projection=list(FIELDS), raw=raw,
                timing="Elapsed wall time from process launch through exit; warm filesystem cache, stdout to /dev/null. "
                       "Includes startup, stream discovery, demux, JSON formatting, all writes and cleanup. "
                       "Instrumented executables ran separately for custody counts.")
    info["stock_build"] = str(stock.relative_to(ROOT)) if stock.is_relative_to(ROOT) else stock.name
    output.write_text(json.dumps(info, indent=2) + "\n")
    return {case: info["cases"][case]["paired_ratios"] for case in CASES}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("prepare", "measure"))
    parser.add_argument("--work", type=Path, required=True)
    parser.add_argument("--stock-build", type=Path, default=DEFAULT_BUILD.parent / "stock")
    parser.add_argument("--native-c", type=Path, default=NATIVE)
    parser.add_argument("--packets", type=int, default=32768)
    parser.add_argument("--blocks", type=int, default=12)
    parser.add_argument("--report", type=Path, default=HERE / "benchmark.json")
    args = parser.parse_args()
    work = args.work.resolve()
    value = (prepare(work, args.stock_build.resolve(), args.native_c.resolve(), args.packets)
             if args.phase == "prepare" else measure(work, args.blocks, args.report))
    print(json.dumps(value, indent=2))
