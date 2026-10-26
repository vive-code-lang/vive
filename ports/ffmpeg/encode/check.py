#!/usr/bin/env python3
"""Independent Y4M → buffered MPEG-4/Matroska oracle for FFmpeg n8.1.1.

python3 ports/ffmpeg/encode/check.py --stock-build DIR [--public EXE --diagnostic EXE]
Add --work DIR to keep the generated fixtures, or --report FILE to retain observations.
"""

import argparse
import json
import os
import re
import subprocess
import sys
import tempfile
from collections import Counter
from contextlib import nullcontext
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

# Stock subprocess, direct packet-byte and decode helpers shared with the remux oracle.
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from remux.check import close_after_output, decoded, dump_bytes, frames, good, run, same, ticks, timeline


@dataclass
class Clip:
    path: Path
    fps: Fraction
    width: int
    height: int
    frames: list
    exact: bool

    @property
    def time_base(self):
        return str(1 / self.fps)


def make_clip(work, name, width, height, fps, count, pattern="flat"):
    """Generate a Y4M stream and keep each authored display frame outside the container."""
    chroma_width, chroma_height = (width + 1) // 2, (height + 1) // 2
    planes = []
    for i in range(count):
        if pattern == "flat":
            y = bytes([32 + (7*i) % 173]) * (width*height)
            u = bytes([96]) * (chroma_width*chroma_height)
            v = bytes([160]) * (chroma_width*chroma_height)
        elif pattern == "range":
            y = bytes((j + 13*i) & 255 for j in range(width*height))
            u = bytes((j + 37*i) & 255 for j in range(chroma_width*chroma_height))
            v = bytes((255 - j + 29*i) & 255 for j in range(chroma_width*chroma_height))
        else:
            # A moving block over a mostly fixed image gives the encoder
            # interframe predictions, B pictures and periodic GOP key frames.
            y = bytes(40 + (x//8*7 + y//8*11) % 100 + i % 3 +
                      37 * (x//8 == (i//3) % 12 and y//8 in (2, 3))
                      for y in range(height) for x in range(width))
            u = bytes(80 + (x//4 + y//4*3) % 30 for y in range(chroma_height) for x in range(chroma_width))
            v = bytes(160 + (2*x//4 + y//4) % 40 for y in range(chroma_height) for x in range(chroma_width))
        planes.append(y + u + v)
    sar, chroma = ("4:3", "420mpeg2") if pattern == "motion" else ("1:1", "420jpeg")
    range_tag = " XCOLORRANGE=FULL" if pattern == "range" else ""
    header = f"YUV4MPEG2 W{width} H{height} F{fps.numerator}:{fps.denominator} Ip A{sar} C{chroma}{range_tag}\n".encode()
    path = work / f"{name}.y4m"
    path.write_bytes(header + b"".join(b"FRAME\n" + frame for frame in planes))
    return Clip(path, fps, width, height, planes, pattern == "flat")


def observe(ffprobe, path, nofill=False):
    fields = ("stream=index,codec_name,codec_type,profile,level,codec_tag_string,width,height,pix_fmt,"
              "sample_aspect_ratio,field_order,color_range,color_space,color_primaries,color_transfer,"
              "chroma_location,r_frame_rate,avg_frame_rate,time_base,extradata:"
              "packet=stream_index,pts,dts,duration,flags,size,data")
    result = json.loads(good([ffprobe, "-v", "error", *(["-fflags", "+nofillin"] if nofill else []),
                              "-show_packets", "-show_streams", "-show_data", "-show_entries", fields,
                              "-of", "json", path]).stdout)
    for stream in result["streams"]:
        stream.pop("disposition", None)
        stream.pop("tags", None)
    for packet in result["packets"]:
        packet["data"] = dump_bytes(packet["data"])
        same("complete ffprobe packet bytes", len(packet["data"]), int(packet["size"]))
    return result


def compare_observation(label, actual, stock):
    same(label + " stream parameters", actual["streams"], stock["streams"])
    same(label + " ordered packet timeline", timeline(actual), timeline(stock))
    for i, (a, b) in enumerate(zip(actual["packets"], stock["packets"], strict=True)):
        same(f"{label} compressed packet {i}", a["data"], b["data"])


def arguments(src, dst, *, limit=None, threads=None):
    args = ["-f", "yuv4mpegpipe", "-i", src, "-an", "-c:v", "mpeg4", "-bf", "2", "-g", "12", "-q:v", "3"]
    if limit is not None:
        args.extend(["-frames:v", str(limit)])
    if threads is not None:
        args.extend(["-threads:v", str(threads)])
    return [*args, "-f", "matroska", dst]


def environment(diagnostic=False, fault=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith("VIVE_ENCODE_")}
    if diagnostic:
        env["VIVE_ENCODE_TRACE"] = "1"
    if fault:
        env["VIVE_ENCODE_FAIL"] = fault
    return env


def encode(exe, mode, src, dest, limit, threads, stdin=None, stdout=None):
    opts = ["-hide_banner", "-loglevel", "verbose", "-debug_ts", "-y"] if mode == "stock" else []
    answer = run([exe, *opts, *arguments(stdin or src, stdout or dest, limit=limit, threads=threads)],
                 data=src.read_bytes() if stdin else None, env=environment(mode == "diagnostic"))
    same(f"{mode} exit. {answer.stderr[-1800:]!r}", answer.returncode, 0)
    if stdout:
        dest.write_bytes(answer.stdout)
    return answer


ENC_IN = re.compile(r"encoder <- type:video frame_pts:(-?\d+) frame_pts_time:\S+ time_base:(\S+)")
ENC_OUT = re.compile(r"encoder -> type:video pkt_pts:(-?\d+) pkt_pts_time:\S+ pkt_dts:(-?\d+) "
                     r"pkt_dts_time:\S+ duration:(\d+)")
MUX_IN = re.compile(r"muxer <- pts:(-?\d+) pts_time:\S+ dts:(-?\d+) dts_time:\S+ duration:(\d+) "
                    r"duration_time:\S+ size:(\d+)")


def stock_clocks(result, clip, expected_count, observation):
    stderr = result.stderr.decode()
    input_pts = [[int(t), tb] for t, tb in ENC_IN.findall(stderr)]
    same("stock accepted authored frame timestamps", input_pts, [[i, clip.time_base] for i in range(expected_count)])
    encoded = [[int(v) for v in m] for m in ENC_OUT.findall(stderr)]
    muxed = [[int(v) for v in m] for m in MUX_IN.findall(stderr)]
    same("stock encoded count", len(encoded), expected_count)
    same("stock packet display timestamps", sorted(q[0] for q in encoded), list(range(expected_count)))
    decode_start = 0 if expected_count == 1 else -1
    same("stock encoder DTS", [q[1] for q in encoded], list(range(decode_start, decode_start + expected_count)))
    same("stock encoder packet durations", [q[2] for q in encoded], [1] * expected_count)
    sizes = [len(p["data"]) for p in observation["packets"]]
    expected_mux = [[*(ticks(v, clip.time_base, "1/1000") for v in row), size]
                    for row, size in zip(encoded, sizes, strict=True)]
    same("stock pre-mux time rescale", muxed, expected_mux)
    return input_pts, encoded, muxed


def validate_pictures(ffmpeg, ffprobe, path, clip, expected_count):
    display = frames(ffprobe, path)
    pts = [f["best_effort_timestamp"] for f in display]
    same("stock-decoded picture timeline", pts, [ticks(i, clip.time_base, "1/1000") for i in range(expected_count)])
    pixels = decoded(ffmpeg, path, "v", "yuv420p")
    expected = b"".join(clip.frames[:expected_count])
    same("decoded YUV extent", len(pixels), len(expected))
    if clip.exact:
        same("complete authored YUV planes in display order", pixels, expected)
    return [[f["best_effort_timestamp"], f["pict_type"]] for f in display], pixels


def accepted(ffmpeg, ffprobe, work, clips, programs):
    rat, motion, odd, tiny, sweep = clips
    cases = [
        ("rational-flat", rat, None, None, None, None),
        ("integer-motion", motion, None, None, None, None),
        ("integer-motion-1thread", motion, None, 1, None, None),
        ("odd-420", odd, None, None, None, None),
        ("natural-one", tiny, None, None, None, None),
        ("limit-1", rat, 1, None, None, None),
        ("limit-2", rat, 2, None, None, None),
        ("limit-3", rat, 3, None, None, None),
        ("limit-4", rat, 4, None, None, None),
        ("larger-than-input", tiny, 8, None, None, None),
        ("pipe-in-file", odd, None, None, "pipe:0", None),
        ("file-to-pipe", rat, None, None, None, "pipe:1"),
        ("dash-to-dash", motion, 13, 1, "-", "-"),
        ("full-range-sweep", sweep, None, None, None, None),
    ]
    reports = {}
    for name, clip, limit, threads, stdin, stdout in cases:
        count = len(clip.frames) if limit is None else min(limit, len(clip.frames))
        report = reports[name] = {
            "source": clip.path.name, "size": [clip.width, clip.height], "frames": len(clip.frames),
            "fps": str(clip.fps), "limit": limit, "threads": threads, "stdin": stdin, "stdout": stdout, "passed": [],
        }
        for mode, exe in programs.items():
            path = work / f"{name} {mode}.mkv"
            result = encode(exe, mode, clip.path, path, limit, threads, stdin, stdout)
            obs, raw = observe(ffprobe, path), observe(ffprobe, path, True)
            display, pixels = validate_pictures(ffmpeg, ffprobe, path, clip, count)
            stream, = obs["streams"]
            same("stream type/name", [stream["codec_type"], stream["codec_name"]], ["video", "mpeg4"])
            same("Matroska clock", stream["time_base"], "1/1000")
            if mode == "stock":
                control, raw_control, decoded_control = obs, raw, pixels
                input_pts, enc, mux = stock_clocks(result, clip, count, obs)
                report.update({"stream": {k: v for k, v in stream.items() if k != "extradata"}, "encoder_frames": input_pts,
                               "encoder_packets": enc, "mux_input": mux, "demux": timeline(obs), "demux_nofill": timeline(raw),
                               "display": display, "decoded_bytes": len(pixels)})
                if clip is motion and count == len(motion.frames):
                    assert set(p[1] for p in display) == {"I", "P", "B"}
                    assert pixels != b"".join(clip.frames), "textured fixture did not exercise lossy decoding"
                if count >= 3:
                    assert [p[0] for p in enc] != sorted(p[0] for p in enc), (name, enc)
                if count >= 2:
                    same("raw Matroska first DTS absent", raw["packets"][0].get("dts"), None)
            else:
                compare_observation(name, obs, control)
                compare_observation(name + " (+nofillin)", raw, raw_control)
                same(name + " decoded display frames", pixels, decoded_control)
                same(name + " decoded picture type and order", display, report["display"])
            if mode == "diagnostic":
                trace = check_trace(result, success=True, count=count, at_limit=limit is not None and limit <= count)
                same(name + " actual encoder output clock/bytes", [r[:4] for r in trace["receive"]],
                     [[*row, mux_row[-1]] for row, mux_row in zip(enc, mux, strict=True)])
                same(name + " native pre-write clock/size", [r[:4] for r in trace["write"]], mux)
                report["trace"] = trace
            report["passed"].append(mode)
    return reports


def range_control(ffmpeg, ffprobe, work, src):
    # Preconvert the authored FULL input with an explicit stock scaler and
    # mark the resulting Y4M LIMITED. Stock must encode the same packets by
    # this route as when it negotiates range directly on the original Y4M.
    limited = good([ffmpeg, "-v", "error", "-i", src.path, "-vf", "scale=in_range=full:out_range=limited",
                    "-pix_fmt", "yuv420p", "-threads", "1", "-f", "rawvideo", "pipe:1"]).stdout
    ylen = src.width*src.height
    size = len(src.frames[0])
    same("converted YUV size", len(limited), size*len(src.frames))
    planes = [limited[i:i+size] for i in range(0, len(limited), size)]
    ymap, cmap = {}, {}
    for before, after in zip(src.frames, planes, strict=True):
        for lut, x, y in [(ymap, before[:ylen], after[:ylen]), (cmap, before[ylen:], after[ylen:])]:
            for a, b in zip(x, y, strict=True):
                same(f"stable conversion for input {a}", lut.setdefault(a, b), b)
    same("observed all 8-bit luma/chroma inputs", [len(ymap), len(cmap)], [256, 256])
    header = src.path.read_bytes().split(b"\n", 1)[0].replace(b"XCOLORRANGE=FULL", b"XCOLORRANGE=LIMITED")
    reference = work / "preconverted limited.y4m"
    reference.write_bytes(header + b"\n" + b"".join(b"FRAME\n" + frame for frame in planes))
    out = work / "preconverted limited.mkv"
    encode(ffmpeg, "stock", reference, out, None, None)
    manual, automatic = observe(ffprobe, out), observe(ffprobe, work / "full-range-sweep stock.mkv")
    same("explicit and implicit conversion packet timeline", timeline(manual), timeline(automatic))
    for i, (a, b) in enumerate(zip(manual["packets"], automatic["packets"], strict=True)):
        same(f"explicit and implicit conversion compressed packet {i}", a["data"], b["data"])
    # The deliberately C420jpeg preconverted input still signals center.
    # The primary full-range case compares native to the actual implicit CLI
    # track, including its left chroma location.
    locations = [obs["streams"][0]["chroma_location"] for obs in (manual, automatic)]
    same("explicit/implicit chroma location", locations, ["center", "left"])
    return {"luma": [ymap[i] for i in range(256)], "chroma": [cmap[i] for i in range(256)],
            "explicit_chroma_location": locations[0], "implicit_chroma_location": locations[1]}


def check_trace(result, *, success, count=None, at_limit=None, drained=False, fault=None):
    """Audit physical frame/packet lifetimes independently of the driver's control flow."""
    owned = {}
    counts = Counter()
    phases, rejects, received, written, done = [], [], [], [], {}
    submitted_frame = occupied_frame = packet = retry = flush_retry = None
    flush = False
    for line in result.stderr.decode(errors="replace").splitlines():
        if line.startswith("VIVE_ENCODE_SEND "):
            _, shell, buffer, pts, status = line.split()
            ident = (int(shell, 16), int(buffer, 16), int(pts))
            same("send uses occupied frame shell", ident[0], occupied_frame)
            assert ident[1], "frame lost its backing storage before send"
            same("send frame timestamp", ident[2], submitted_frame)
            if retry is not None:
                previous, progress = retry
                same("resubmit identical AVFrame, data and PTS", ident, previous)
                assert len(written) > progress, "retried frame before a packet made progress"
            retry = (ident, len(written)) if int(status) < 0 else None
        elif line.startswith("VIVE_ENCODE_TS "):
            _, site, pts, dts, duration, size, after_flush = line.split()
            row = list(map(int, (pts, dts, duration, size, after_flush)))
            same("observed accepted NULL before delayed packet", bool(row[-1]), flush)
            (received if site == "receive" else written).append(row)
        elif line.startswith("VIVE_ENCODE "):
            _, action, site, handle, code = line.split()
            handle, code = int(handle, 16), int(code)
            counts[action + "/" + site] += 1
            if action == "acquire":
                assert handle and site not in owned, (line, owned)
                owned[site] = handle
            elif action == "release":
                same("release acquired " + site, handle, owned.pop(site))
            elif action == "dirty":
                raise AssertionError("retained native reference: " + line)
            elif action == "empty":
                same("cleared AVFrame/AVPacket reference", code, 0)
                if site in ("read", "unref", "free_frame"):
                    same("inspect current frame shell", handle, owned["frame"])
                    if site == "unref":
                        same("unref exactly one retained frame", handle, occupied_frame)
                        occupied_frame = retry = None
                    else:
                        same(site + " sees an empty frame", occupied_frame, None)
                else:
                    same("inspect current packet shell", handle, owned["packet"])
                    if site in ("write", "drop"):
                        same("consume exactly one packet", handle, packet)
                        packet = None
                    else:
                        same(site + " sees an empty packet", packet, None)
            elif (action, site) == ("read", "frame"):
                same("no input overwrite", occupied_frame, None)
                same("read into live frame shell", handle, owned["frame"])
                occupied_frame, submitted_frame = handle, code
            elif (action, site) == ("receive", "ok"):
                same("receive into live packet shell", handle, owned["packet"])
                same("no packet overwrite", packet, None)
                packet = handle
            elif action == "flush":
                same("flush live codec", handle, owned["encoder"])
                if flush_retry is not None:
                    assert len(written) > flush_retry, "repeated NULL before a packet made progress"
                flush_retry = len(written) if site == "again" else None
                if site == "ok":
                    assert not flush, "submitted NULL twice"
                    flush = True
            elif action == "phase":
                same("mux phase belongs to live output", handle, owned["output"])
                phases.append([site, code])
            elif action == "reject":
                rejects.append(f"{site}:{code}")
            elif action == "done":
                done[site] = code
    assert counts, "diagnostic binary emitted no stage events"
    same("unreleased native resources", owned, {})
    same("live frame ref on exit", occupied_frame, None)
    same("live packet ref on exit", packet, None)
    same("refusal ordinals", rejects, [fault] if fault else [])
    same("header and trailer attempts", [x[0] for x in phases], ["header", "trailer"] if phases else [])
    if success:
        same("native successful frame and packet counters", done, {"frames": counts["send/ok"], "packets": counts["write/ok"]})
        same("successful trailer", phases[-1][1], 0)
    else:
        same("no successful completion after failure", done, {})
    if count is not None:
        same("source frames admitted", counts["read/frame"], count)
        same("encoder accepted each frame once", counts["send/ok"], count)
        same("actual writes equal input frames", counts["write/ok"], count)
    if success or drained:
        same("accepted NULL once", counts["flush/ok"], 1)
        same("receive reaches end after NULL", counts["receive/eof"], 1)
        if count:
            assert any(r[-1] for r in received), "no delayed encoder output after accepted NULL"
    if at_limit is True:
        same("frame cap avoids a source EOF read", counts["read/eof"] + counts["read/error"], 0)
    if at_limit is False and (success or drained):
        same("source EOF/error caused drain", counts["read/eof"] + counts["read/error"], 1)
    return {"counts": dict(counts), "phases": phases, "rejects": rejects,
            "receive": received, "write": written, "delayed": sum(row[-1] for row in received)}


def injected(ffmpeg, ffprobe, work, clip, exe):
    cases = ["input_open:1", "encoder_open:1", "output_new:1", "header:1", "frame_new:1", "packet_new:1",
             "read:6", "read_again:2", "send:5", "send_again:1", "send_again:5", "receive:2", "receive_again:1",
             "flush:1", "flush_again:1", "write:3", "frame_unref:3", "trailer:1", "frame_free:1",
             "packet_free:1", "encoder_close:1", "output_close:1", "input_close:1"]
    records = {}
    for fault in cases:
        r = run([exe, *arguments(clip.path, "pipe:1")], env=environment(True, fault))
        # Injected EAGAIN on send/NULL allows progress only if an actual
        # encoder packet is available. An eager receiver can have none left.
        may_retry = fault in ("send_again:5", "flush_again:1")
        success = r.returncode == 0
        if not may_retry:
            same(fault + " command status", success, fault == "read_again:2")
        read_fault = fault == "read:6"
        count = len(clip.frames) if success else 5 if read_fault else None
        trace = check_trace(r, success=success, count=count, drained=read_fault, fault=fault)
        rec = records[fault] = {"exit": r.returncode, "output_bytes": len(r.stdout), "trace": trace}
        if success or read_fault:
            dst = work / (fault.replace(":", "-") + ".mkv")
            dst.write_bytes(r.stdout)
            reference = work / ("clean 5.mkv" if read_fault else "rational-flat stock.mkv")
            obs = observe(ffprobe, dst)
            compare_observation(fault + " complete admitted frames", obs, observe(ffprobe, reference))
            display, _ = validate_pictures(ffmpeg, ffprobe, dst, clip, count)
            rec["demux"] = timeline(obs)
            rec["display"] = display
        if fault == "write:3":
            same("refused real native write", trace["counts"].get("write/error"), 1)
            same("two packets precede refused native write", trace["counts"].get("write/ok"), 2)
        if success and may_retry:
            event = "send/again" if fault.startswith("send") else "flush/again"
            assert trace["counts"].get(event), "expected real retry observation"
    return records


def edges(ffmpeg, ffprobe, work, clip, programs):
    original = clip.path.read_bytes()
    header, payload = original.split(b"\n", 1)
    fsize = 6 + len(clip.frames[0])
    m422 = bytes([72]) * (clip.width*clip.height) + bytes([111, 150]) * (clip.width*clip.height//2)
    cases = [
        ("bad-magic", b"XYZ" + original[3:], None, "refuse"),
        ("mixed-interlace", original.replace(b" Ip ", b" Im ", 1), None, "refuse"),
        ("interlaced", original.replace(b" Ip ", b" It ", 1), None, "outside"),
        ("non-420", header.replace(b"C420jpeg", b"C422") + b"\nFRAME\n" + m422, None, "outside"),
        ("header-only", header + b"\n", None, "empty"),
        ("limit-zero", original, 0, "empty"),
    ]
    results = {}
    for name, raw_input, limit, policy in cases:
        src = work / (name + ".y4m")
        src.write_bytes(raw_input)
        results[name] = {}
        for mode, exe in programs.items():
            opts = ["-v", "error", "-y"] if mode == "stock" else []
            r = run([exe, *opts, *arguments(src, "pipe:1", limit=limit)], env=environment(mode == "diagnostic"))
            success = policy == "empty" or (mode == "stock" and policy == "outside")
            same(f"{mode} {name} success; stderr={r.stderr[-700:]!r}", r.returncode == 0, success)
            row = results[name][mode] = {"exit": r.returncode, "output_bytes": len(r.stdout)}
            if not success:
                same(name + " refusal before header", r.stdout, b"")
            else:
                assert r.stdout.startswith(b"\x1a\x45\xdf\xa3"), (name, r.stderr[-240:])
                path = work / f"{name} {mode}.mkv"
                path.write_bytes(r.stdout)
                if policy == "empty":
                    probe_empty = run([ffprobe, "-v", "error", "-show_packets", "-of", "json", path])
                    assert probe_empty.returncode and not json.loads(probe_empty.stdout).get("packets"), name
                else:
                    row["packets"] = len(observe(ffprobe, path)["packets"])
            if mode == "diagnostic" and (success or b"VIVE_ENCODE " in r.stderr):
                row["trace"] = check_trace(r, success=success, count=0 if success else None, at_limit=limit == 0)

    # A physical final EOF only credits complete planes. A corrupt marker is
    # a different demux result: default FFmpeg drains and succeeds, while
    # -xerror fails after the exact same already-admitted frames are drained.
    damaged = [
        ("truncated-after-two", 2, b"FRAME\n" + clip.frames[2][:-1], False),
        ("truncated-after-five", 5, b"FRAME\n" + clip.frames[5][:-1], False),
        ("final-marker-only", 5, b"FRAME\n", False),
        ("partial-marker-eof", 5, b"FRAM", False),
        ("bad-marker", 5, b"BROKE\n" + clip.frames[5], True),
        ("bad-marker-then-valid", 5, b"BROKE\n" + clip.frames[5] + b"FRAME\n" + clip.frames[6], True),
        ("trailing-newline", 5, b"\n", True),
    ]
    finite = {}
    for count in (2, 5):
        src = work / f"clean {count}.y4m"
        src.write_bytes(header + b"\n" + payload[:count*fsize])
        dest = work / f"clean {count}.mkv"
        encode(ffmpeg, "stock", src, dest, None, None)
        finite[count] = observe(ffprobe, dest)
    for label, count, end, malformed in damaged:
        src = work / (label + ".y4m")
        src.write_bytes(header + b"\n" + payload[:count*fsize] + end)
        for strict in (False, True):
            name = label + ("-xerror" if strict else "-default")
            row = results[name] = {}
            for mode, exe in programs.items():
                opts = ["-hide_banner", "-loglevel", "verbose", "-debug_ts", "-y"] if mode == "stock" else []
                dest = work / f"{name} {mode}.mkv"
                r = run([exe, *opts, *(["-xerror"] if strict else []), *arguments(src, dest)],
                        env=environment(mode == "diagnostic"))
                success = not (strict and malformed)
                same(f"{mode} {name} success; stderr={r.stderr[-700:]!r}", r.returncode == 0, success)
                obs = observe(ffprobe, dest)
                compare_observation(name + " flushed finite prefix", obs, finite[count])
                display, _ = validate_pictures(ffmpeg, ffprobe, dest, clip, count)
                info = row[mode] = {"exit": r.returncode, "demux": timeline(obs), "display": display}
                if mode == "stock":
                    _, enc, mux = stock_clocks(r, clip, count, obs)
                if mode == "diagnostic":
                    trace = check_trace(r, success=success, count=count, at_limit=False, drained=True)
                    same(name + " drained prefix mux input", [v[:4] for v in trace["write"]], mux)
                    info["trace"] = trace
    return results


def io_errors(work, clip, programs):
    # Enough texture to exceed an OS pipe's capacity after an active consumer
    # reads 8192 bytes then closes. The exact number of written packets can vary.
    import random
    rng = random.Random(81731)
    large = work / "large noise.y4m"
    with large.open("wb") as out:
        out.write(b"YUV4MPEG2 W128 H96 F25:1 Ip A1:1 C420jpeg\n")
        for _ in range(120):
            out.write(b"FRAME\n")
            out.write(rng.randbytes(128*96*3//2))
    report = {}
    for mode, exe in programs.items():
        opts = ["-v", "error", "-y"] if mode == "stock" else []
        env = environment(mode == "diagnostic")
        failures = {}
        for name, src, dest in [("missing-input", work / "missing.y4m", "pipe:1"),
                                ("missing-output-parent", clip.path, work / "absent" / "out.mkv")]:
            r = run([exe, *opts, *arguments(src, dest)], env=env)
            assert r.returncode and not r.stdout, (mode, name, r.returncode)
            failures[name] = {"exit": r.returncode}
            if mode == "diagnostic" and b"VIVE_ENCODE " in r.stderr:
                failures[name]["trace"] = check_trace(r, success=False)
        read_fd, write_fd = os.pipe()
        os.close(read_fd)
        with os.fdopen(write_fd, "wb") as broken:
            r = run([exe, *opts, *arguments(clip.path, "pipe:1")], stdout=broken, env=env)
        assert r.returncode, "command reported success to already closed reader"
        failures["closed-before-header"] = {"exit": r.returncode}
        if mode == "diagnostic":
            failures["closed-before-header"]["trace"] = check_trace(r, success=False)
        r = close_after_output([exe, *opts, *arguments(large, "pipe:1")], env)
        assert r.returncode, "command reported success after consumer closed during output"
        failures["closed-during-body"] = {"exit": r.returncode, "consumer_read": 8192}
        if mode == "diagnostic":
            trace = check_trace(r, success=False)
            assert trace["counts"].get("write/ok", 0) > 0, "consumer closed before any successful write"
            same("one physical failure in the middle of output", trace["counts"].get("write/error"), 1)
            failures["closed-during-body"]["trace"] = trace
        report[mode] = failures
    return report


def capped_tail(ffmpeg, ffprobe, work, clip, programs):
    # Stock's demux thread may encounter the unused bad marker before an
    # output frame cap takes effect. Record its exit separately from the
    # complete media comparison. The checked command reads on demand.
    src = work / "bad-marker.y4m"
    report = {}
    for cap in (1, 5):
        for stdin in (False, True):
            name = f"cap-{cap}-" + ("stdin" if stdin else "file")
            report[name] = {}
            for mode, exe in programs.items():
                dest = work / f"{name} {mode}.mkv"
                opts = ["-v", "error", "-y"] if mode == "stock" else []
                r = run([exe, *opts, "-xerror", *arguments("pipe:0" if stdin else src, dest, limit=cap)],
                        data=src.read_bytes() if stdin else None, env=environment(mode == "diagnostic"))
                obs = observe(ffprobe, dest)
                display, _ = validate_pictures(ffmpeg, ffprobe, dest, clip, cap)
                row = report[name][mode] = {"exit": r.returncode, "demux": timeline(obs), "display": display}
                if mode == "stock":
                    control = obs
                else:
                    same("cap stops before unused corrupt input", r.returncode, 0)
                    compare_observation(name, obs, control)
                if mode == "diagnostic":
                    row["trace"] = check_trace(r, success=True, count=cap, at_limit=True)
    return report


def campaign(args, work):
    ffmpeg, ffprobe = args.stock / "ffmpeg", args.stock / "ffprobe"
    versions = {p.name: good([p, "-version"]).stdout.decode().splitlines()[0] for p in (ffmpeg, ffprobe)}
    assert all("version 8.1.1" in v for v in versions.values()), versions
    programs = {"stock": ffmpeg}
    if args.public:
        programs["public"] = args.public
    if args.diagnostic:
        programs["diagnostic"] = args.diagnostic
    clips = [
        make_clip(work, "flat rational", 48, 32, Fraction(24000, 1001), 37),
        make_clip(work, "inter motion", 96, 64, Fraction(25), 129, "motion"),
        make_clip(work, "odd chroma", 47, 31, Fraction(30000, 1001), 11),
        make_clip(work, "one frame", 48, 32, Fraction(30000, 1001), 1),
        make_clip(work, "full sweep", 47, 31, Fraction(30000, 1001), 13, "range"),
    ]
    for clip in clips:
        same("stock Y4M decoder returns all authored planes", decoded(ffmpeg, clip.path, "v", "yuv420p"),
             b"".join(clip.frames))
    result = {
        "stock_version": versions, "programs": list(programs),
        "columns": {"encoder_frames": ["pts", "time_base"], "encoder_packets": ["pts", "dts", "duration"],
                    "mux_input": ["pts", "dts", "duration", "size"],
                    "demux": ["stream", "pts", "dts", "duration", "size", "flags"], "display": ["pts", "picture_type"]},
        "accepted": accepted(ffmpeg, ffprobe, work, clips, programs),
        "full_range_control": range_control(ffmpeg, ffprobe, work, clips[-1]),
        "edge_cases": edges(ffmpeg, ffprobe, work, clips[0], programs),
        "capped_unused_tail": capped_tail(ffmpeg, ffprobe, work, clips[0], programs),
        "io_failures": io_errors(work, clips[0], programs),
    }
    if args.diagnostic:
        result["injected"] = injected(ffmpeg, ffprobe, work, clips[0], args.diagnostic)
    if args.public:
        dest = work / "hooks inert.mkv"
        r = good([args.public, *arguments(clips[0].path, dest)], env=environment(True, "header:1"))
        assert b"VIVE_ENCODE" not in r.stderr, r.stderr
        compare_observation("release ignores hook variables", observe(ffprobe, dest),
                            observe(ffprobe, work / "rational-flat stock.mkv"))
        result["public_ignores_hooks"] = True
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock-build", "--stock", dest="stock", type=Path, required=True,
                        help="directory with pinned unmodified FFmpeg 8.1.1 binaries")
    parser.add_argument("--public", "--app", dest="public", type=Path, help="public encoder command")
    parser.add_argument("--diagnostic", type=Path, help="same command with test hooks enabled")
    parser.add_argument("--work", type=Path, help="retain fixtures in a new directory below this path")
    parser.add_argument("--report", type=Path, help="write packet/clock/trace JSON")
    args = parser.parse_args()
    if args.work:
        args.work.mkdir(parents=True, exist_ok=True)
        target = nullcontext(tempfile.mkdtemp(prefix="run-", dir=args.work))
    else:
        target = tempfile.TemporaryDirectory(prefix="vive-encode-")
    with target as folder:
        if args.work:
            print(f"Generated fixtures: {folder}", flush=True)
        try:
            result = campaign(args, Path(folder))
        except (AssertionError, subprocess.TimeoutExpired) as error:
            if args.report:
                args.report.write_text(json.dumps({"passed": False, "first_failure": str(error)}) + "\n")
            raise
    if args.report:
        args.report.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print(f"Passed {len(result['accepted'])} encodes, {len(result['edge_cases'])} input/limit cases and "
          f"four I/O failures across {', '.join(result['programs'])}.")


if __name__ == "__main__":
    main()
