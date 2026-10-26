"""Qualify two-stream Matroska recoding, then compare the complete stock and Vive commands."""
import argparse
import csv
from datetime import datetime, timezone
from fractions import Fraction
import json
import os
from pathlib import Path
import platform
import random
import resource
import runpy
import struct
import subprocess
import sys
import time
import wave

PORT = Path(__file__).resolve().parents[3]
ROOT = PORT.parents[1]
sys.path.insert(0, str(PORT))
from authoring.recode.bench_control import summary
from recode.av.check import command
from recode.stock_check import planes, trace
from reference import CACHE, RELEASE, REVISION
from remux.check import decoded, frames, good, mux_rows, same
from results.recode.bench import BLOCKS, CASES, SEED, command as video_command, execute

# Sample count, first audio timestamp (milliseconds), and audio's source stream index.
AUDIO = {"short": (18000, 0, 1), "medium": (144017, 73, 0), "large": (159991, 0, 1)}
ARMS = ("stock", "vive")
PACKET = ["stream_index", "pts", "dts", "duration", "size", "flags"]
STREAM = ("index,codec_type,codec_name,profile,level,codec_tag_string,time_base,width,height,pix_fmt,"
          "field_order,color_space,color_range,color_primaries,color_transfer,chroma_location,"
          "sample_aspect_ratio,r_frame_rate,avg_frame_rate,has_b_frames,sample_rate,channels,extradata")


def make_input(stock, fixtures, work, name, retained):
    count, offset, audio_index = AUDIO[name]
    source = work / (name + "-input.mkv")
    video = fixtures / (name + ".mkv")
    samples = b"".join(struct.pack("<h", (i * 7919 + i // 17) % 65536 - 32768) for i in range(count))
    if retained is not None:
        return retained / source.name, video, samples
    wav = work / (name + ".wav")
    with wave.open(str(wav), "wb") as f:
        f.setparams((1, 2, 48000, count, "NONE", ""))
        f.writeframes(samples)
    first, second = ("1:a:0", "0:v:0") if audio_index == 0 else ("0:v:0", "1:a:0")
    good([stock, "-v", "error", "-y", "-i", video, "-itsoffset", f"{offset / 1000:.3f}",
          "-i", wav, "-map", first, "-map", second, "-c", "copy", "-f", "matroska", source])
    return source, video, samples


def inspect(stock, path):
    ffprobe = stock.with_name("ffprobe")
    args = ["-show_streams", "-show_packets", "-show_data", "-show_entries",
            "stream=" + STREAM + ":packet=" + ",".join(PACKET), "-of", "json", path]
    info = json.loads(good([ffprobe, "-v", "error", *args]).stdout)
    tracks = [{k: v for k, v in s.items() if k not in ("disposition", "tags", "side_data_list")}
              for s in info["streams"]]
    def clocks(info):
        return [[p.get(k) for k in PACKET] for p in info["packets"]]
    raw = json.loads(good([ffprobe, "-v", "error", "-fflags", "+nofillin", *args]).stdout)
    timeline = clocks(info)
    media = {}
    for s in tracks:
        kind, idx = s["codec_type"], s["index"]
        elementary = good([stock, "-v", "error", "-i", path, "-map", f"0:{idx}", "-c", "copy",
                           "-f", "data", "pipe:1"]).stdout
        sizes = [int(r[4]) for r in timeline if r[0] == idx]
        same(kind + " exported packet extents", len(elementary), sum(sizes))
        media[kind] = elementary
    display = [[i["best_effort_timestamp"], i["pict_type"]] for i in frames(ffprobe, path)]
    return (dict(streams=tracks, packet_columns=PACKET, default=timeline, nofill=clocks(raw), display=display),
            media)


def run_to(argv, path, env):
    with path.open("wb") as f:
        return execute(argv, env, f)


def tracks(facts, index, clock="default"):
    return [row[1:] for row in facts[clock] if row[0] == index]


def stock_case(stock, fixtures, work, name, env, retained):
    width, height, pictures, num, den = CASES[name]
    count, offset, audio_idx = AUDIO[name]
    src, video, samples = make_input(stock, fixtures, work, name, retained)
    source, data = inspect(stock, src)
    original, orig_data = inspect(stock, video)
    same("unchanged input MPEG-4 payloads", data["video"], orig_data["video"])
    same("unchanged input video packet clocks", tracks(source, 1-audio_idx), tracks(original, 0))
    same("unchanged input video display", source["display"], original["display"])
    same("authored raw PCM packets", data["audio"], samples)
    input_audio = source["streams"][audio_idx]
    same("source audio clock", (input_audio["codec_name"], input_audio["sample_rate"],
         input_audio["channels"], input_audio["time_base"]), ("pcm_s16le", "48000", 1, "1/1000"))
    input_video = source["streams"][1-audio_idx]
    same("source video profile", (input_video["width"], input_video["height"], input_video["field_order"],
         input_video["pix_fmt"], input_video["color_range"], input_video["chroma_location"]),
         (width, height, "progressive", "yuv420p", "tv", "left"))
    for i, (pts, _) in enumerate(source["display"]):
        assert abs(pts - Fraction(i*den*1000, num)) <= 1
    same("complete input pictures", len(source["display"]), pictures)
    used = 0
    for pts, dts, dur, size, _ in tracks(source, audio_idx):
        same("PCM PTS/DTS", dts, pts)
        assert abs(pts - offset - Fraction(used * 1000, 48000)) <= 1
        assert abs(dur - Fraction(int(size) * 500, 48000)) <= 1
        used += int(size) // 2
    same("all original PCM samples", used, count)
    video_end = Fraction(pictures * den, num)
    audio_end = Fraction(offset, 1000) + Fraction(count, 48000)
    expected_end = {"short": 0, "medium": -1, "large": 1}[name]
    same("authored track ends", (audio_end > video_end) - (audio_end < video_end), expected_end)

    out = work / (name + "-stock.mkv")
    cmd = command(stock, src, "-")
    debug = [cmd[0], "-v", "verbose", "-nostats", "-debug_ts", *cmd[3:]]
    log = run_to(debug, out, env)
    (work / (name + "-stock.log")).write_bytes(log)
    ref, payload = inspect(stock, out)
    same("output stream order", [s["codec_name"] for s in ref["streams"]], ["mpeg4", "pcm_s16le"])
    for clock in ("default", "nofill"):
        same(clock + " audio clocks", tracks(ref, 1, clock), tracks(source, audio_idx, clock))
    same("copied PCM payload", payload["audio"], samples)
    same("stock PCM decoded to authored samples", decoded(stock, out, "a", ""), samples)
    solo = work / (name + "-video-only.mkv")
    solo_log = run_to(video_command(stock, video, debug=True), solo, env)
    solo_facts, solo_payload = inspect(stock, solo)
    same("independent video stream", ref["streams"][0], solo_facts["streams"][0])
    for clock in ("default","nofill"):
        same(clock + " independent video clocks", tracks(ref, 0, clock), tracks(solo_facts, 0, clock))
    same("independent video-only compressed bytes", payload["video"], solo_payload["video"])
    same("independent decoded pictures", ref["display"], solo_facts["display"])
    pixels = planes(stock, out)
    same("independent complete decoded YUV", pixels, planes(stock, solo))
    same("decoded video extents", len(pixels), width*height*3//2*pictures)
    assert "B" in [t for _,t in ref["display"]]
    video_events = b"\n".join(line for line in log.splitlines() if line.startswith(b"[vost#0:0/"))
    premux = trace(video_events)["mux"]
    audio_mux = mux_rows(log)
    same("independent video pre-mux packets", premux, trace(solo_log)["mux"])
    same("stock pre-mux video events", len(premux), pictures)
    same("PCM sample packet clocks submitted to the muxer", audio_mux,
         [[1, pts, dts, dur, int(size)] for pts, dts, dur, size, _ in tracks(ref, 1)])
    meta = dict(width=width, height=height, expected_pictures=pictures, fps=[num,den],
                samples=count, first_audio_ms=offset, input_audio_index=audio_idx,
                video_duration_exact_seconds=str(video_end), audio_end_exact_seconds=str(audio_end),
                input_file_bytes=src.stat().st_size, input_video_packets=len(source["display"]),
                output_file_bytes=out.stat().st_size, video_payload_bytes=len(payload["video"]),
                pcm_payload_bytes=len(samples), decoded_yuv_bytes=len(pixels), input=source, stock=ref,
                stock_video_premux_pts_dts_duration_size=premux,
                stock_pcm_premux_index_pts_dts_duration_size=audio_mux)
    return src, meta, payload, pixels, samples


def custody_witness(port, log, mode, clocks):
    # The upstream direct-run scripts import an unqualified "check" from their own directory.
    code = ("import json,sys\nsys.path.insert(0, '.')\nfrom custody import inspect\n"
            "print(json.dumps(inspect(**json.load(sys.stdin))))")
    result = subprocess.run([sys.executable, "-c", code], cwd=port/"recode/av",
                            input=json.dumps(dict(log=log, mode=mode, clocks=clocks)).encode(), capture_output=True)
    if result.returncode:
        raise RuntimeError(result.stderr.decode())
    return json.loads(result.stdout)


def gate_hooks(hooks, port, stock, src, work, name, env, info, wanted, pixels, samples):
    clocks = [[0, *r] for r in info["stock_video_premux_pts_dts_duration_size"]]
    clocks += info["stock_pcm_premux_index_pts_dts_duration_size"]
    flags = ("VIVE_PARALLEL_TRACE", "VIVE_RECODE_TRACE", "VIVE_ENCODE_TRACE", "VIVE_TRANSCODE_TRACE")
    traced_env = dict(env, **dict.fromkeys(flags, "1"))
    out = work / (name + "-hooks.mkv")
    log = run_to(command(hooks, src, "-"), out, traced_env)
    (work /(name+"-hooks.log")).write_bytes(log)
    record = custody_witness(port, log.decode(), "complete", clocks)
    actual, payload = inspect(stock, out)
    same("diagnostic interleaved packet and display clocks", actual, info["stock"])
    for kind in ("video", "audio"):
        same("diagnostic " + kind + " packet bytes", payload[kind], wanted[kind])
    same("diagnostic decoded YUV", planes(stock, out), pixels)
    same("diagnostic authored PCM", decoded(stock, out, "a", ""), samples)
    info["diagnostic"] = record

    out = work / (name + "-write3.mkv")
    with out.open("wb") as f:
        failed = subprocess.run(command(hooks, src, "-"), stdin=subprocess.DEVNULL, stdout=f, stderr=subprocess.PIPE,
                                env=dict(traced_env, VIVE_ENCODE_FAIL="write:3"), timeout=30)
    same("third packet failure exit", failed.returncode, 1)
    (work /(name+"-write3.log")).write_bytes(failed.stderr)
    text = failed.stderr.decode()
    record = custody_witness(port, text, "write3", clocks)
    events = [l.split() for l in text.splitlines()]
    reject, = [r for r in events if r[:3] == ["VIVE_ENCODE", "reject", "write"]]
    error, = [r for r in events if r[:3] == ["VIVE_ENCODE", "write", "error"]]
    same("third refusal on the same packet shell",
         [int(reject[4]), error[3], int(error[4])], [3, reject[3], -22])
    attempted = record["submitted"]
    same("three attempted pre-mux writes", len(attempted), 3)
    for stream in (0, 1):
        prefix = [r for r in attempted if r[0] == stream]
        same("refused run stock prefix", prefix, [r for r in clocks if r[0] == stream][:len(prefix)])
    partial, partial_data = inspect(stock, out)
    same("two committed Matroska packets", len(partial["default"]), 2)
    for stream, kind in enumerate(("video", "audio")):
        written = [r for r in attempted[:2] if r[0] == stream]
        count = len(written)
        size = sum(r[4] for r in written)
        same("physical accepted packet replay", tracks(partial, stream, "nofill"),
             tracks(info["stock"], stream, "nofill")[:count])
        same("actual two-packet prefix " + kind, partial_data[kind], wanted[kind][:size])
    info["third_write_refusal"] = dict(ordinal=int(reject[4]), rejected_packet=reject[3],
        error_packet=error[3], error_code=int(error[4]), attempts=attempted,
        retained_packets=partial["nofill"], resources=record["acquired_and_released"], decoder_joined=record["decoder_joined"])


def qualify_duration(stock, clients, src, work, name, source_facts, pixels, samples):
    # Read the Info bytes with the same independent parser that observed the missing field.
    observe = runpy.run_path(str(PORT / "results/recode/av/b9d23b1/macos/bench-duration.py"))["observe"]
    probe = stock.with_name("ffprobe")
    expected = {"short": (375, 375), "medium": (4003, 4004), "large": (3333, 3333)}[name]
    result = dict(input=observe(probe, src))
    for transport, ticks in zip(("stdout", "seekable"), expected, strict=True):
        records = result[transport] = {}
        for arm, exe in clients.items():
            if transport == "stdout":
                out = work / f"{name}-{arm}.mkv"
            else:
                out = work / f"{name}-{arm}-seekable.mkv"
                good(command(exe, src, out))
            details = observe(probe, out)
            field = details["segment_info"]["duration_element"]
            if field is None:
                raise AssertionError(f"{name}/{arm}/{transport}: missing Matroska Segment Duration")
            same("physical Segment Duration", field["ticks"], ticks)
            same("FFprobe format.duration", details["ffprobe"]["format"]["duration"], f"{ticks/1000:.6f}")
            if transport == "seekable":
                facts, payload = inspect(stock, out)
                if arm == "stock":
                    seek_facts, seek_payload = facts, payload
                else:
                    same("seekable stream parameters, packet clocks and pictures", facts, seek_facts)
                    for kind in ("video", "audio"):
                        same("seekable " + kind + " packet bytes", payload[kind], seek_payload[kind])
                same("seekable decoded YUV", planes(stock, out), pixels)
                same("seekable authored PCM", decoded(stock, out, "a", ""), samples)
                same("seekable and stdout display", facts["display"], source_facts["display"])
            records[arm] = details
        for arm in clients.keys() - {"stock"}:
            same("identical encoded duration field", records[arm]["segment_info"]["duration_element"]["hex"],
                 records["stock"]["segment_info"]["duration_element"]["hex"])
    return result


def measure(commands, env):
    # Order matches the shared recode control. Keep warmup timing, argv and exits too.
    rng = random.Random(SEED)
    schedule = []
    for block in (1, 2):
        warm = list(commands)
        rng.shuffle(warm)
        schedule += [("warmup", block, name, i, arm) for i, (name, arm) in enumerate(warm, 1)]
    orders = {}
    for name in AUDIO:
        orders[name] = [ARMS, ARMS[::-1]] * (BLOCKS // 2)
        rng.shuffle(orders[name])
    for block in range(1, BLOCKS+1):
        names = list(AUDIO)
        rng.shuffle(names)
        for name in names:
            schedule += [("measured", block, name, i, arm) for i, arm in enumerate(orders[name][block-1], 1)]
    warmups, rows = [], []
    for phase, block, name, position, arm in schedule:
        argv = commands[name, arm]
        before = resource.getrusage(resource.RUSAGE_CHILDREN)
        utc_start = time.time_ns()
        begin = time.perf_counter_ns()
        proc = subprocess.run(argv, env=env, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        wall_ns = time.perf_counter_ns() - begin
        utc_end = time.time_ns()
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        if proc.returncode:
            raise RuntimeError(proc.stderr.decode(errors="replace"))
        r = dict(block=block, workload=name, position=position, arm=arm, wall_ns=wall_ns, exit_status=proc.returncode,
                 start_unix_ns=utc_start, end_unix_ns=utc_end, child_user_ns=round((after.ru_utime-before.ru_utime)*1e9),
                 child_sys_ns=round((after.ru_stime-before.ru_stime)*1e9))
        (warmups if phase == "warmup" else rows).append(r)
    return warmups, rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", required=True, type=Path)
    p.add_argument("--vive", type=Path)
    p.add_argument("--hooks", type=Path, help="matching diagnostic client for custody and pre-mux guards")
    p.add_argument("--app-source", type=Path, default=ROOT/"ports/ffmpeg", help="immutable candidate's ports/ffmpeg")
    p.add_argument("--revision")
    p.add_argument("--compiler-revision")
    p.add_argument("--library-revision")
    p.add_argument("--library-patch-revision")
    p.add_argument("--fixtures", type=Path, default=CACHE/"recode-bench/regenerated-fixtures")
    p.add_argument("--retained-inputs", type=Path, help="read the existing name-input.mkv files without regenerating them")
    p.add_argument("--duration-report", type=Path, help="require stock-matched Segment Duration and media on stdout and named files")
    p.add_argument("--work", required=True, type=Path)
    p.add_argument("--gate", required=True, type=Path)
    p.add_argument("--measure", type=Path)
    a = p.parse_args()
    if a.duration_report and not (a.vive and a.hooks):
        p.error("--duration-report requires both release clients")
    if a.hooks and not a.vive:
        p.error("--hooks requires --vive")
    if a.measure and not all((a.vive, a.hooks, a.revision, a.compiler_revision, a.library_revision, a.library_patch_revision)):
        p.error("--measure requires qualified --vive and --hooks and all four source revisions")
    if a.measure and (a.measure.exists() or a.measure.with_suffix(".tsv").exists()):
        p.error("timing output already exists")
    a.work.mkdir(parents=True, exist_ok=True)
    stock = a.stock.resolve()
    env = {k:v for k,v in os.environ.items() if not k.startswith(("VIVE_", "ASAN_", "UBSAN_"))}
    version = good([stock, "-version"]).stdout.decode().splitlines()[:3]
    assert f"version {RELEASE} " in version[0]
    observations, commands, durations = {}, {}, {}
    for name in AUDIO:
        src, info, wanted, pixels, samples = stock_case(stock, a.fixtures, a.work, name, env, a.retained_inputs)
        commands[name, "stock"] = command(stock, src, "-")
        if a.vive:
            dest = a.work / (name + "-vive.mkv")
            commands[name, "vive"] = command(a.vive.resolve(), src, "-")
            run_to(commands[name, "vive"], dest, env)
            facts, data = inspect(stock, dest)
            same("reopened media, interleaved packet clocks and display order", facts, info["stock"])
            for kind in ("video","audio"):
                same(kind + " all packets with matched extents", data[kind], wanted[kind])
            same("candidate display YUV bytes", planes(stock, dest), pixels)
            same("candidate original authored PCM", decoded(stock, dest, "a", ""), samples)
            info["candidate_output_file_bytes"] = dest.stat().st_size
        if a.hooks:
            gate_hooks(a.hooks.resolve(), a.app_source.resolve(), stock, src, a.work, name, env, info, wanted, pixels, samples)
        if a.duration_report:
            clients = {"stock":stock, "vive":a.vive.resolve(), "hooks":a.hooks.resolve()}
            durations[name] = qualify_duration(stock, clients, src, a.work, name, info["stock"], pixels, samples)
        observations[name] = info
    refs = dict(ffmpeg=REVISION, candidate=a.revision, compiler=a.compiler_revision,
                hybrid_library=a.library_revision, image2_patch=a.library_patch_revision)
    programs = {"stock":stock, **{k:v.resolve() for k,v in [("vive",a.vive), ("hooks",a.hooks)] if v}}
    sizes = {k:dict(bytes=v.stat().st_size, path="$VIVE_ROOT/" + str(v.relative_to(ROOT))
                    if v.is_relative_to(ROOT) else "$" + k.upper()) for k,v in programs.items()}
    result = dict(revisions=refs, stock_banner=version, executables=sizes,
                  candidate_checked=bool(a.vive), workloads=observations)
    a.gate.parent.mkdir(parents=True, exist_ok=True)
    a.gate.write_text(json.dumps(result, separators=(",", ":"))+"\n")
    if a.duration_report:
        a.duration_report.parent.mkdir(parents=True, exist_ok=True)
        a.duration_report.write_text(json.dumps(dict(revisions=refs, cases=durations), indent=2)+"\n")
    print(f"Admitted {sum(c['expected_pictures'] for c in observations.values())} pictures; "
          f"{sum(c['samples'] for c in observations.values())} PCM samples; checked={bool(a.vive)}", flush=True)
    if a.measure:
        start, initial_load = datetime.now(timezone.utc).isoformat(), os.getloadavg()
        warmups, rows = measure(commands, env)
        finish = datetime.now(timezone.utc).isoformat()
        print(f"Measured processes finished {finish}.", flush=True)
        raw = a.measure.with_suffix(".tsv")
        with raw.open("x", newline="") as f:
            w = csv.DictWriter(f, fieldnames=rows[0], delimiter="\t", lineterminator="\n")
            w.writeheader()
            w.writerows(rows)
        def stats(items):
            return summary(items, tuple(AUDIO), ARMS, (("vive", "stock"),))
        wall = stats(rows)
        cpu = stats([dict(row, wall_ns=row["child_user_ns"]+row["child_sys_ns"]) for row in rows])
        for name in AUDIO:
            wall[name]["cpu_ratios"] = cpu[name]["wall_ratios"]
        a.measure.write_text(json.dumps(dict(
            revisions=refs, executables=sizes, gate=a.gate.name, duration_gate=a.duration_report.name if a.duration_report else None, raw=raw.name,
            host=dict(platform=platform.platform(), cpu=good(["sysctl","-n","machdep.cpu.brand_string"]).stdout.decode().strip(),
                      logical_cpus=os.cpu_count(),python=platform.python_version(),placement="OS default"),
            started_utc=start, finished_utc=finish, initial_load=initial_load,final_load=os.getloadavg(),
            seed=SEED, bootstrap_seed=SEED+1, bootstrap_draws=10000, blocks=BLOCKS,
            warmups_per_arm_workload=2, stdout="nonseekable Matroska to null device",
            warmups=warmups, cwd="$VIVE_ROOT", runner_argv=[sys.executable.rsplit("/",1)[-1]]+sys.argv,
            argv={n:{arm:[str(x).replace(str(ROOT),"$VIVE_ROOT") for x in commands[n,arm]] for arm in ARMS} for n in AUDIO},
            command_template=command("PROGRAM", "INPUT.mkv", "-"), summary=wall), indent=2)+"\n")


if __name__ == "__main__":
    main()
