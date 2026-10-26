#!/usr/bin/env python3
"""Black-box packet-copy oracle. Requires stock FFmpeg n8.1.1 and ffprobe.

python3 ports/ffmpeg/remux/check.py --stock DIR --work WORK --report record.json
Add --app VIVE_FFMPEG and --diagnostic HOOK_BUILD to replay the same cases.
"""

import argparse
import json
import os
import re
import struct
import subprocess
import tempfile
import wave
import zlib
from fractions import Fraction
from pathlib import Path


ANNEX_B = Path(__file__).resolve().parents[1] / "results/h264-idct/streams/high.h264"


def same(label, actual, expected):
    if actual != expected:
        if isinstance(actual, bytes) and isinstance(expected, bytes):
            i = next((i for i, (a, b) in enumerate(zip(actual, expected)) if a != b), min(len(actual), len(expected)))
            raise AssertionError(f"{label}: byte {i}, lengths {len(actual)}/{len(expected)}")
        raise AssertionError(f"{label}: observed {actual!r}, expected {expected!r}")


def run(argv, *, data=None, env=None, stdout=subprocess.PIPE):
    return subprocess.run(argv, input=data, stdout=stdout, stderr=subprocess.PIPE, env=env, timeout=30)


def good(argv, **kwargs):
    result = run(argv, **kwargs)
    if result.returncode:
        raise AssertionError(f"{argv} exited {result.returncode}: {result.stderr.decode(errors='replace')}")
    return result


def chunk(kind, body):
    return struct.pack(">I", len(body)) + kind + body + struct.pack(">I", zlib.crc32(kind + body))


def png_frame(i):
    w, h = 19, 13
    rgb = bytes((x * 17 + y * 31 + channel * 47 + i * 19) & 255
                for y in range(h) for x in range(w) for channel in range(3))
    scanlines = b"".join(b"\0" + rgb[y*w*3:(y+1)*w*3] for y in range(h))
    header = struct.pack(">IIBBBBB", w, h, 8, 2, 0, 0, 0)
    packet = (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", header) + chunk(b"IDAT", zlib.compress(scanlines))
              + chunk(b"IEND", b""))
    return packet, rgb


def fixtures(ffmpeg, work):
    def ff(*args):
        good([ffmpeg, "-v", "error", "-y", *args])

    pngs, rgbs = zip(*(png_frame(i) for i in range(14)))
    (work / "frames.pngs").write_bytes(b"".join(pngs))
    pcm = []
    for track in range(2):
        samples = b"".join(struct.pack("<hh", (i*197 + track*599) % 65536 - 32768,
                                       (i*571 + track*333 + 1234) % 65536 - 32768) for i in range(8400))
        with wave.open(str(work / f"audio-{track}.wav"), "wb") as out:
            out.setparams((2, 2, 11025, 0, "NONE", ""))
            out.writeframes(samples)
        pcm.append(samples)

    png = work / "audio first.mov"
    ff("-f", "image2pipe", "-framerate", "24000/1001", "-c:v", "png", "-i", work / "frames.pngs",
       "-i", work / "audio-0.wav", "-i", work / "audio-1.wav", "-map", "1:a", "-map", "0:v", "-map", "2:a",
       "-c", "copy", "-video_track_timescale", "90000", "-movflags", "+faststart", png)
    video = work / "video only.mov"
    ff("-i", png, "-map", "0:v:0", "-c", "copy", "-movflags", "+faststart", video)
    negative = work / "negative.mkv"
    ff("-copyts", "-i", png, "-map", "0:v:0", "-c", "copy", "-output_ts_offset", "-0.250",
       "-avoid_negative_ts", "disabled", "-f", "matroska", negative)
    positive = work / "late.mkv"
    ff("-copyts", "-i", png, "-map", "0:v:0", "-map", "0:a:0", "-c", "copy", "-output_ts_offset", "1.250",
       "-f", "matroska", positive)

    # The encoder has a B-frame reorder delay. The planes are constant per frame
    # so this compressed stream still decodes to the exact independently authored YUV.
    yuv = b"".join(bytes([32 + i*9])*512 + bytes([96])*128 + bytes([160])*128 for i in range(17))
    (work / "b-frames.yuv").write_bytes(yuv)
    bframes = work / "B frames.mov"
    ff("-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", "32x16", "-r", "24000/1001", "-i", work / "b-frames.yuv",
       "-i", work / "audio-0.wav", "-map", "0:v", "-map", "1:a", "-c:v", "mpeg4", "-q:v", "2", "-bf", "2",
       "-g", "12", "-threads", "1", "-c:a", "copy", "-video_track_timescale", "90000", "-movflags", "+faststart", bframes)
    return png, video, negative, positive, bframes, pngs, b"".join(rgbs), yuv, pcm


def dump_bytes(dump):
    # ffprobe prints 16 hex bytes, two spaces, then an ASCII rendering per line.
    return bytes.fromhex(" ".join(line.split(":", 1)[1].lstrip().split("  ", 1)[0]
                                  for line in dump.splitlines() if ":" in line))


STREAM_FIELDS = "index,codec_type,codec_name,time_base,width,height,pix_fmt,sample_rate,channels,extradata"
PACKET_FIELDS = "stream_index,pts,dts,duration,size,flags,data,pos"


def probe(ffprobe, path, *, nofill=False):
    args = [ffprobe, "-v", "error"]
    if nofill:
        args += ["-fflags", "+nofillin"]
    out = json.loads(good([*args, "-show_packets", "-show_streams", "-show_data", "-show_entries",
                           f"stream={STREAM_FIELDS}:packet={PACKET_FIELDS}", "-of", "json", path]).stdout)
    for stream in out["streams"]:
        stream.pop("disposition", None)
        stream.pop("tags", None)
        stream.pop("side_data_list", None)
    for packet in out["packets"]:
        packet["data"] = dump_bytes(packet["data"])
        same("ffprobe hexdump width", len(packet["data"]), int(packet["size"]))
    return out


def frames(ffprobe, path):
    return json.loads(good([ffprobe, "-v", "error", "-select_streams", "v:0", "-show_frames", "-show_entries",
                            "frame=best_effort_timestamp,pict_type,pkt_pos", "-of", "json", path]).stdout)["frames"]


def packets(observation, index):
    return [p for p in observation["packets"] if p["stream_index"] == index]


def decoded(ffmpeg, path, kind, fmt):
    args = [ffmpeg, "-v", "error", "-copyts", "-i", path, "-map", f"0:{kind}:0"]
    if kind == "v":
        args += ["-fps_mode", "passthrough", "-pix_fmt", fmt, "-threads", "1", "-f", "rawvideo"]
    else:
        args += ["-c:a", "pcm_s16le", "-f", "s16le"]
    return good([*args, "pipe:1"]).stdout


def nearest(x):
    return int(x + Fraction(1, 2)) if x >= 0 else -int(-x + Fraction(1, 2))


def ticks(value, src, dst):
    return nearest(value * Fraction(src) / Fraction(dst))


def arguments(src, dst, audio):
    args = ["-copyts", "-i", src, "-map", "0:v:0"]
    if audio:
        args += ["-map", audio]
    return [*args, "-c", "copy", "-f", "matroska", dst]


# -debug_ts records what the stock CLI gives the muxer before Matroska
# chooses its block timestamps and the next reader infers missing fields.
MUX_LINE = re.compile(r"\[[av]ost#0:(\d+)/copy[^\]]*\] muxer <- pts:(\S+) pts_time:\S+ "
                      r"dts:(\S+) dts_time:\S+ duration:(\S+) duration_time:\S+ size:(\d+)")


def mux_rows(stderr):
    return [[None if field == "NOPTS" else int(field) for field in match.groups()]
            for match in MUX_LINE.finditer(stderr.decode())]


def native_rows(stderr):
    rows = []
    for line in stderr.decode(errors="replace").splitlines():
        if line.startswith("VIVE_REMUX_TS "):
            rows.append([None if value == str(-(1 << 63)) else int(value) for value in line.split()[1:]])
    return rows


def compare_submitted(stderr, submitted, nstreams):
    # The two applications can feed their muxers in a different interleave
    # order. Within each stream, the native calls must submit identical ticks.
    actual = native_rows(stderr)
    for i in range(nstreams):
        same(f"native pre-mux timestamps, stream {i}", [r for r in actual if r[0] == i],
             [r for r in submitted if r[0] == i])


def timeline(observation):
    return [[p["stream_index"], p.get("pts"), p.get("dts"), p.get("duration"), int(p["size"]), p["flags"]]
            for p in observation["packets"]]


def compare_output(label, actual, control):
    same(label + " stream parameters", actual["streams"], control["streams"])
    same(label + " ordered packet timeline", timeline(actual), timeline(control))
    for i, (got, want) in enumerate(zip(actual["packets"], control["packets"], strict=True)):
        same(f"{label} packet {i} payload", got["data"], want["data"])


def qualify_source(ffmpeg, ffprobe, media):
    png, video, negative, positive, bframes, pngs, rgb, yuv, pcm = media
    obs = {p: probe(ffprobe, p) for p in [png, video, negative, positive, bframes]}
    same("MOV input stream order", [s["codec_name"] for s in obs[png]["streams"]], ["pcm_s16le", "png", "pcm_s16le"])
    same("B-picture input stream order", [s["codec_name"] for s in obs[bframes]["streams"]], ["mpeg4", "pcm_s16le"])
    for path, index, audio in [(png, 0, pcm[0]), (png, 2, pcm[1]), (bframes, 1, pcm[0])]:
        same("independent source PCM", b"".join(p["data"] for p in packets(obs[path], index)), audio)
    for path in [png, video, negative, positive]:
        i = next(s["index"] for s in obs[path]["streams"] if s["codec_name"] == "png")
        same("independent PNG packet bytes", [p["data"] for p in packets(obs[path], i)], list(pngs))
        same("independent RGB pixels", decoded(ffmpeg, path, "v", "rgb24"), rgb)
    same("independent MPEG-4 display-order YUV", decoded(ffmpeg, bframes, "v", "yuv420p"), yuv)
    b = packets(obs[bframes], 0)
    assert b[0]["dts"] < 0 and [p["pts"] for p in b] != sorted(p["pts"] for p in b)
    assert "B" in [f["pict_type"] for f in frames(ffprobe, bframes)]
    assert packets(obs[negative], 0)[0]["pts"] < 0
    assert packets(obs[positive], 0)[0]["pts"] > 0
    return obs


def qualify_output(ffmpeg, ffprobe, source, src_path, output, obs, submitted, rgb, yuv, pcm, audio):
    types = ["video"] + (["audio"] if audio and any(s["codec_type"] == "audio" for s in source["streams"]) else [])
    same("mapped stream order", [s["codec_type"] for s in obs["streams"]], types)
    for out_stream, kind in zip(obs["streams"], types, strict=True):
        in_stream = next(s for s in source["streams"] if s["codec_type"] == kind)
        src = packets(source, in_stream["index"])
        dst = packets(obs, out_stream["index"])
        rows = [r for r in submitted if r[0] == out_stream["index"]]
        label = f"{src_path.name} mapped {kind}"
        same(label + " codec", out_stream["codec_name"], in_stream["codec_name"])
        same(label + " payload count", len(src), len(dst))
        same(label + " CLI submitted count", len(rows), len(src))
        std = (in_stream["time_base"], out_stream["time_base"])
        # The default Matroska muxer offsets this single-stream negative PNG
        # sequence by its first timestamp. A positive start must stay positive.
        offset = -min(0, ticks(src[0]["pts"], *std))
        for i, (original, result, row) in enumerate(zip(src, dst, rows, strict=True)):
            same(f"{label} payload {i}", result["data"], original["data"])
            expected = [ticks(original[k], *std) if k in original else None for k in ("pts", "dts", "duration")]
            same(f"{label} CLI submitted scalars {i}", row[1:], [*expected, len(original["data"])])
            same(f"{label} Matroska PTS {i}", result["pts"], expected[0] + offset)
            # A/V block duration can be inferred by the reader. For these
            # fixtures that duration truncates below the nearest mux-input tick.
            duration = (int(Fraction(1001, 24000) / Fraction(out_stream["time_base"])) if kind == "video"
                        else int(Fraction(len(result["data"]), 4*11025) / Fraction(out_stream["time_base"])))
            same(f"{label} demux duration {i}", result["duration"], duration)
    codec = obs["streams"][0]["codec_name"]
    same("independent decoded video", decoded(ffmpeg, output, "v", "rgb24" if codec == "png" else "yuv420p"),
         rgb if codec == "png" else yuv)
    display = frames(ffprobe, output)
    timestamps = [f["best_effort_timestamp"] for f in display]
    same("decoded frame display times", timestamps, sorted(p["pts"] for p in packets(obs, 0)))
    if codec == "mpeg4":
        assert "B" in [f["pict_type"] for f in display]
    if "audio" in types:
        same("independent decoded PCM", decoded(ffmpeg, output, "a", None), pcm[0])


def raw_boundary(label, raw, plain):
    src = packets(raw, 0)[0]
    decoded_src = packets(plain, 0)[0]
    if plain["streams"][0]["codec_name"] == "mpeg4":
        same(label + " Matroska raw B DTS", src.get("dts"), None)
        same(label + " Matroska reconstructed B DTS", decoded_src["dts"], -41)
    else:
        same(label + " Matroska raw PNG PTS", src.get("pts"), None)
        same(label + " Matroska inferred PNG PTS", decoded_src["pts"], decoded_src["dts"])


def run_copy(exe, src, dst, audio, stdin, stdout, *, stock=False, env=None):
    args = [exe, *(["-hide_banner", "-loglevel", "verbose", "-debug_ts", "-y"] if stock else [])]
    input_name = "-" if stdin == "-" else "pipe:0" if stdin else src
    output_name = "-" if stdout == "-" else "pipe:1" if stdout else dst
    result = run([*args, *arguments(input_name, output_name, audio)],
                 data=src.read_bytes() if stdin else None, env=env)
    if result.returncode == 0 and stdout:
        dst.write_bytes(result.stdout)
    return result


def successes(ffmpeg, ffprobe, work, media, sources, binaries):
    png, video, negative, positive, bframes, _, rgb, yuv, pcm = media
    cases = [
        ("audio-first", png, "0:a:0", False, False),
        ("audio-omitted", png, None, False, False),
        ("video-first-b", bframes, "0:a:0", False, False),
        ("present-optional", bframes, "0:a:0?", False, False),
        ("absent-optional", video, "0:a:0?", False, False),
        ("negative-presentation", negative, None, False, False),
        ("positive-presentation", positive, "0:a:0", False, False),
        ("stdin-file", png, "0:a:0", True, False),
        ("file-stdout", bframes, "0:a:0", False, True),
        ("stdin-stdout", png, "0:a:0", True, True),
        ("stdio-dashes", bframes, "0:a:0", "-", "-"),
    ]
    report = {}
    for name, src, audio, stdin, stdout in cases:
        record = report[name] = {"source": src.name, "audio_map": audio, "stdin": stdin, "stdout": stdout}
        for mode, exe in binaries.items():
            dst = work / f"{name} {mode}.mkv"
            result = run_copy(exe, src, dst, audio, stdin, stdout, stock=mode == "stock", env=environment(mode))
            same(f"{mode} {name} exit, stderr={result.stderr[-1200:]!r}", result.returncode, 0)
            obs = probe(ffprobe, dst)
            raw = probe(ffprobe, dst, nofill=True)
            if mode == "stock":
                submitted = mux_rows(result.stderr)
                control, control_raw = obs, raw
                record["mux_input"] = submitted
                record["demux"] = timeline(obs)
                record["demux_nofill"] = timeline(raw)
                record["frames"] = [[f["best_effort_timestamp"], f["pict_type"]] for f in frames(ffprobe, dst)]
            else:
                compare_output(name, obs, control)
                compare_output(name + " (+nofillin)", raw, control_raw)
            raw_boundary(name, raw, obs)
            qualify_output(ffmpeg, ffprobe, sources[src], src, dst, obs, submitted, rgb, yuv, pcm, audio)
            if mode == "diagnostic":
                trace = check_trace(result, success=True)
                same("native writes match committed packets", trace["counts"]["write/ok"], len(obs["packets"]))
                same("native reads/drops match input", trace["counts"].get("empty/drop", 0) + len(obs["packets"]),
                     len(sources[src]["packets"]))
                compare_submitted(result.stderr, submitted, len(obs["streams"]))
                record["trace"] = trace
        record["passed"] = list(binaries)
    return report


def leading_nonkey(ffmpeg, ffprobe, work, bframes, yuv, binaries):
    # Join the MPEG-4 stream two packets into a GOP. Stock's noise BSF
    # drops the first two packets without touching the remaining payloads.
    src = work / "joined mid GOP.mkv"
    good([ffmpeg, "-v", "error", "-y", "-copyts", "-i", bframes, "-map", "0:v:0", "-c", "copy",
          "-bsf:v", r"noise=drop=lt(n\,2)", "-avoid_negative_ts", "disabled", "-f", "matroska", src])
    original = packets(probe(ffprobe, bframes), 0)
    source = probe(ffprobe, src)
    joined = packets(source, 0)
    same("incomplete GOP source packets", [p["data"] for p in joined], [p["data"] for p in original[2:]])
    same("source leading key flags", [p["flags"][0] for p in joined[:3]], ["_", "_", "K"])
    record = {"source": timeline(source), "outputs": {}}
    for policy, discarded in [("default", 2), ("copyinkf", 0)]:
        row = record["outputs"][policy] = {"discarded": discarded, "decoded_frames": 11, "passed": []}
        for mode, exe in binaries.items():
            out = work / f"joined {mode} {policy}.mkv"
            args = arguments(src, out, None)
            if policy == "copyinkf":
                args.insert(args.index("-f"), "-copyinkf")
            r = good([exe, *(["-hide_banner", "-loglevel", "verbose", "-debug_ts", "-y"]
                             if mode == "stock" else []), *args], env=environment(mode))
            obs = probe(ffprobe, out)
            same("key-start policy " + mode, [p["data"] for p in obs["packets"]],
                 [p["data"] for p in joined[discarded:]])
            # Both extra B packets lack the preceding reference pictures. Only
            # the 11 pictures beginning with display-frame six can be decoded.
            same("mid-GOP decoded suffix " + mode, decoded(ffmpeg, out, "v", "yuv420p"), yuv[6*768:])
            if mode == "stock":
                control, raw_control, submitted = obs, probe(ffprobe, out, nofill=True), mux_rows(r.stderr)
                row.update({"mux_input": submitted, "demux": timeline(obs), "demux_nofill": timeline(raw_control)})
            else:
                compare_output("mid-GOP", obs, control)
                compare_output("mid-GOP (+nofillin)", probe(ffprobe, out, nofill=True), raw_control)
            if mode == "diagnostic":
                trace = check_trace(r, success=True)
                same("leading refs released", trace["counts"].get("empty/drop", 0), discarded)
                compare_submitted(r.stderr, submitted, 1)
                row["trace"] = trace
            row["passed"].append(mode)
    return record


def missing_dts(ffmpeg, ffprobe, work, binaries):
    # Assign a 24 fps clock to an existing timestamp-free, reordered Annex B
    # bitstream. The stock decoder pairs each display picture with the offset
    # of its original compressed packet. No guessed PTS reorder pattern.
    positions = {f["pkt_pos"]: i for i, f in enumerate(frames(ffprobe, ANNEX_B))}
    original = probe(ffprobe, ANNEX_B)
    order = [positions[p["pos"]] for p in original["packets"]]
    same("decoded H.264 picture/packet correspondence", sorted(order), list(range(48)))
    pts = str(order[-1])
    for i in reversed(range(len(order) - 1)):
        pts = rf"if(eq(N\,{i})\,{order[i]}\,{pts})"
    src = work / "clocked H264.mkv"
    good([ffmpeg, "-v", "error", "-y", "-i", ANNEX_B, "-c", "copy", "-r", "24", "-bsf:v",
          f"setts=pts={pts}:dts=N-2:duration=1", "-f", "matroska", src])
    source = probe(ffprobe, src)
    sp = source["packets"]
    same("source presentation order", [p["pts"] for p in sp], [ticks(t, "1/24", "1/1000") for t in order])
    same("missing H.264 source DTS ordinals", [i for i, p in enumerate(sp) if "dts" not in p], [0, 1])
    expected = [[0, p["pts"], p.get("dts"), p["duration"], len(p["data"])] for p in sp]
    reference = decoded(ffmpeg, ANNEX_B, "v", "yuv420p")
    same("original H.264 decoded YUV extent", len(reference), 48*320*192*3//2)
    same("clocking retains all decoded samples", decoded(ffmpeg, src, "v", "yuv420p"), reference)
    record = {"input": timeline(source), "demux_nofill": timeline(probe(ffprobe, src, nofill=True)),
              "decoded_bytes": len(reference), "passed": []}
    for mode, exe in binaries.items():
        out = work / f"reclocked {mode}.mkv"
        r = run_copy(exe, src, out, None, False, False, stock=mode == "stock", env=environment(mode))
        same(mode + " missing DTS copy", r.returncode, 0)
        obs, raw = probe(ffprobe, out), probe(ffprobe, out, nofill=True)
        for i, (p, q) in enumerate(zip(sp, obs["packets"], strict=True)):
            same(f"H.264 copied packet {i}", q["data"], p["data"])
        same("H.264 copy decoded samples", decoded(ffmpeg, out, "v", "yuv420p"), reference)
        if mode == "stock":
            control, raw_control = obs, raw
            submitted = mux_rows(r.stderr)
            stock_expected = [row.copy() for row in expected]
            stock_expected[0][2], stock_expected[1][2] = -83, -42
            same("stock fills only two absent DTS before mux", submitted, stock_expected)
            record.update({"stock_mux_input": submitted, "output_demux": timeline(obs),
                           "output_demux_nofill": timeline(raw)})
        else:
            compare_output("H.264 missing DTS", obs, control)
            compare_output("H.264 missing DTS (+nofillin)", raw, raw_control)
        if mode == "diagnostic":
            record["trace"] = check_trace(r, success=True)
            record["native_mux_input"] = native_rows(r.stderr)
            same("native pre-mux clock for missing DTS", record["native_mux_input"], submitted)
        record["passed"].append(mode)
    return record


def backward_audio(ffmpeg, ffprobe, work, video, rgb, binaries):
    # Set a relative SimpleBlock timecode in an otherwise stock-generated
    # Matroska file. Disable CRCs at creation so the edited container remains valid.
    pcm = b"".join(struct.pack("<h", (i*97 + 257) % 65536 - 32768) for i in range(8192))
    wav = work / "clock 16k.wav"
    with wave.open(str(wav), "wb") as f:
        f.setparams((1, 2, 16000, 0, "NONE", ""))
        f.writeframes(pcm)
    src = work / "backward PCM.mkv"
    good([ffmpeg, "-v", "error", "-y", "-i", video, "-i", wav, "-map", "0:v:0", "-map", "1:a:0",
          "-c", "copy", "-write_crc32", "0", "-f", "matroska", src])
    unedited = probe(ffprobe, src)
    audio = packets(unedited, 1)
    same("stock PCM block times", [p["pts"] for p in audio], list(range(0, 512, 64)))
    pos = int(audio[2]["pos"])
    data = bytearray(src.read_bytes())
    same("audio block track VINT", data[pos], 0x82)
    relative = struct.unpack_from(">h", data, pos + 1)[0]
    struct.pack_into(">h", data, pos + 1, relative - 96)
    src.write_bytes(data)
    source = probe(ffprobe, src)
    audio = packets(source, 1)
    same("regressed audio DTS", [p["dts"] for p in audio[:4]], [0, 64, 32, 192])
    same("regressed packet payload bytes", b"".join(p["data"] for p in audio), pcm)
    oracle = {0: packets(source, 0), 1: audio}
    record = {"source": timeline(source), "passed": []}
    for mode, exe in binaries.items():
        out = work / f"corrected PCM {mode}.mkv"
        r = run_copy(exe, src, out, "0:a:0", False, False, stock=mode == "stock", env=environment(mode))
        same(mode + " regressed PCM copy", r.returncode, 0)
        obs, raw = probe(ffprobe, out), probe(ffprobe, out, nofill=True)
        for index, source_packets in oracle.items():
            result_packets = packets(obs, index)
            for i, (before, after) in enumerate(zip(source_packets, result_packets, strict=True)):
                same(f"corrected stream {index}, packet {i}", after["data"], before["data"])
        same("corrected audio DTS", [p["dts"] for p in packets(obs, 1)[:4]], [0, 64, 64, 192])
        same("regressed PCM decoded bytes", decoded(ffmpeg, out, "a", None), pcm)
        same("unaffected display-order RGB", decoded(ffmpeg, out, "v", "rgb24"), rgb)
        if mode == "stock":
            control, raw_control, submitted = obs, raw, mux_rows(r.stderr)
            for i, row in enumerate(r for r in submitted if r[0] == 1):
                t = 64 if i == 2 else audio[i]["pts"]
                same("stock corrected PCM pre-mux packet", row, [1, t, t, 64, 2048])
            record.update({"stock_mux_input": submitted, "output_demux": timeline(obs), "output_demux_nofill": timeline(raw)})
        else:
            compare_output("backward audio", obs, control)
            compare_output("backward audio (+nofillin)", raw, raw_control)
        if mode == "diagnostic":
            record["trace"] = check_trace(r, success=True)
            record["native_mux_input"] = native_rows(r.stderr)
            compare_submitted(r.stderr, submitted, 2)
        record["passed"].append(mode)
    return record


def environment(mode, fault=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith("VIVE_REMUX_")}
    if mode == "diagnostic":
        env["VIVE_REMUX_TRACE"] = "1"
    if fault:
        env["VIVE_REMUX_FAIL"] = fault
    return env


def check_trace(result, *, success, fault=None):
    events = []
    for line in result.stderr.decode(errors="replace").splitlines():
        if line.startswith("VIVE_REMUX "):
            _, action, site, pointer, value = line.split()
            events.append((action, site, int(pointer, 16), int(value)))
    assert events, "diagnostic binary emitted no trace"
    owned, occupied, counts, rejects, phases = {}, None, {}, [], []
    for action, site, handle, value in events:
        counts[action + "/" + site] = counts.get(action + "/" + site, 0) + 1
        if action == "acquire":
            assert handle and site not in owned, (site, handle)
            owned[site] = handle
        elif action == "release":
            same(site + " released handle", owned.pop(site), handle)
        elif (action, site) == ("read", "packet"):
            same("read over occupied shell", occupied, None)
            same("read uses live packet", owned["packet"], handle)
            occupied = handle
        elif action == "map":
            same("mapped ref belongs to shell", occupied, handle)
        elif action == "empty":
            same("physical packet reference cleared", value, 0)
            same("empty observation uses live shell", owned["packet"], handle)
            if site in ("write", "drop"):
                same(site + " must consume exactly one read ref", occupied, handle)
                occupied = None
            else:
                same(site + " sees no outstanding ref", occupied, None)
        elif action == "dirty":
            raise AssertionError(f"{site} retained native reference {handle:x}")
        elif action == "reject":
            rejects.append(f"{site}:{value}")
            if site in ("map", "clock", "set_dts"):
                same("ref survives refused " + site, occupied, handle)
        elif action == "phase":
            same("phase uses live output", owned["output"], handle)
            phases.append([site, value])
    same("unreleased native handles", owned, {})
    same("unconsumed final packet ref", occupied, None)
    same("observed injections", rejects, [fault] if fault else [])
    same("header/trailer attempts paired", [p[0] for p in phases], ["header", "trailer"] if phases else [])
    if success:
        same("complete writes counter", events[-1], ("done", "packets", 0, counts["write/ok"]))
        same("success trailer status", phases[-1][1], 0)
    else:
        same("failure may not report success", counts.get("done/packets", 0), 0)
    return {"counts": counts, "phases": phases, "rejects": rejects}


def close_after_output(argv, env):
    # stderr may fill a pipe while the diagnostic runs. Read the real media
    # pipe before closing its reader, and spool the independent trace to disk.
    with tempfile.TemporaryFile() as stderr, subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=stderr, env=env) as p:
        prefix = p.stdout.read(8192)
        same("consumer received muxed bytes", len(prefix), 8192)
        p.stdout.close()
        status = p.wait(timeout=30)
        stderr.seek(0)
        return subprocess.CompletedProcess(argv, status, None, stderr.read())


def refusals(ffmpeg, ffprobe, work, media, binaries):
    png, video, _, _, _, _, _, _, _ = media
    sources = probe(ffprobe, png)
    # This retained public Annex B elementary stream has no container clock.
    h264 = probe(ffprobe, ANNEX_B)
    same("untimestamped Annex B access units", len(h264["packets"]), 48)
    assert all("pts" not in p and "dts" not in p for p in h264["packets"])
    long_input = work / "long PCM.mov"
    good([ffmpeg, "-v", "error", "-y", "-stream_loop", "31", "-i", png, "-map", "0:v:0", "-map", "0:a:0",
          "-c", "copy", "-movflags", "+faststart", long_input])
    result = {}
    for mode, exe in binaries.items():
        outcomes = result[mode] = {}
        opts = ["-v", "error", "-xerror", "-y"] if mode == "stock" else []
        for name, source, destination, audio in [
            ("missing-required-audio", video, "pipe:1", "0:a:0"),
            ("wav-missing-video", work / "audio-0.wav", "pipe:1", None),
            ("missing-input", work / "absent.mov", "pipe:1", None),
            ("missing-output-parent", png, work / "absent" / "output.mkv", "0:a:0"),
        ]:
            refused = run([exe, *opts, *arguments(source, destination, audio)], env=environment(mode))
            assert refused.returncode and not refused.stdout, (name, mode, refused.returncode, len(refused.stdout))
            outcomes[name] = {"exit": refused.returncode}
            if mode == "diagnostic":
                if name == "missing-input":
                    assert b"open input" in refused.stderr and b"VIVE_REMUX " not in refused.stderr
                else:
                    outcomes[name]["custody"] = check_trace(refused, success=False)

        read, write = os.pipe()
        os.close(read)
        with os.fdopen(write, "wb") as broken:
            refused = run([exe, *opts, *arguments(png, "pipe:1", "0:a:0")], stdout=broken, env=environment(mode))
        assert refused.returncode != 0, "closed stdout reader accepted"
        outcomes["closed-pipe"] = {"exit": refused.returncode}
        if mode == "diagnostic":
            outcomes["closed-pipe"]["custody"] = check_trace(refused, success=False)

        broken = close_after_output([exe, *opts, *arguments(long_input, "pipe:1", "0:a:0")], environment(mode))
        assert broken.returncode, "reader closed midstream but copy succeeded"
        # The exact number crossing a real OS pipe depends on its scheduling.
        outcomes["closed-midstream"] = {"exit": broken.returncode, "consumer_read": 8192}
        if mode == "diagnostic":
            trace = check_trace(broken, success=False)
            assert trace["counts"]["write/ok"] > 0 and trace["counts"]["write/error"] == 1
            outcomes["closed-midstream"]["custody"] = trace

        absent = run([exe, *(["-hide_banner", "-loglevel", "verbose", "-debug_ts", "-y"] if mode == "stock" else []),
                      *arguments(ANNEX_B, "pipe:1", None)], env=environment(mode))
        assert absent.returncode and absent.stdout, (mode, absent.stderr)
        outcomes["unknown-packet-timestamps"] = {"exit": absent.returncode, "output_bytes": len(absent.stdout)}
        if mode == "stock":
            stock_unknown = mux_rows(absent.stderr)
            same("stock untimed H.264 submission", stock_unknown, [[0, None, -80, 42, 7731]])
            outcomes["unknown-packet-timestamps"]["mux_input"] = stock_unknown
        if mode == "diagnostic":
            trace = check_trace(absent, success=False)
            same("native Matroska rejected packet", trace["counts"].get("write/error"), 1)
            native_unknown = native_rows(absent.stderr)
            same("untimed H.264 reached native muxer", native_unknown, stock_unknown)
            outcomes["unknown-packet-timestamps"]["mux_input"] = native_unknown
            outcomes["unknown-packet-timestamps"]["custody"] = trace

        if mode != "diagnostic":
            continue
        for fault in ["input_open:1", "input_streams:1", "stream_kind:2", "output_new:1", "add_stream:2", "header:1",
                      "packet_new:1", "read:4", "read_again:2", "map:3", "drop:1", "write:3", "io_write:1",
                      "io_write:2", "trailer:1", "packet_free:1", "output_close:1", "input_close:1",
                      "clock:2", "set_dts:1"]:
            retry = fault.startswith("read_again:")
            src, audio = (work / "clocked H264.mkv", None) if fault.startswith("set_dts:") else (png, "0:a:0")
            injected = run([exe, *arguments(src, "pipe:1", audio)], env=environment(mode, fault))
            same(fault + " command result", injected.returncode == 0, retry)
            trace = check_trace(injected, success=retry, fault=fault)
            outcomes[fault] = {"exit": injected.returncode, "output_bytes": len(injected.stdout), **trace}
            if not trace["phases"]:
                same(fault + " header refusal emitted bytes", injected.stdout, b"")
            if fault == "write:3":
                same(fault + " refused native write", trace["counts"].get("write/error"), 1)
            if fault in ("read:4", "map:3", "write:3", "drop:1", "clock:2") or retry:
                # Cleanup writes a readable trailer after these failures. A
                # written prefix must contain only exact source-order packets.
                partial = work / (fault.replace(":", "-") + ".mkv")
                partial.write_bytes(injected.stdout)
                decoded = probe(ffprobe, partial)
                same(fault + " committed packet count", len(decoded["packets"]), trace["counts"]["write/ok"])
                for dest_idx, src_idx in [(0, 1), (1, 0)]:
                    got = [p["data"] for p in packets(decoded, dest_idx)]
                    expected = [p["data"] for p in packets(sources, src_idx)]
                    same(fault + " accepted packet prefix", got, expected if retry else expected[:len(got)])
            if retry:
                same("retryable read observed exactly once", trace["counts"].get("read/again"), 1)
    return result


def campaign(args, work):
    ffmpeg, ffprobe = args.stock / "ffmpeg", args.stock / "ffprobe"
    versions = {x.name: good([x, "-version"]).stdout.decode().splitlines()[0] for x in (ffmpeg, ffprobe)}
    assert all("version 8.1.1" in v for v in versions.values()), versions
    binaries = {"stock": ffmpeg}
    if args.app:
        binaries["release"] = args.app
    if args.diagnostic:
        binaries["diagnostic"] = args.diagnostic
    media = fixtures(ffmpeg, work)
    sources = qualify_source(ffmpeg, ffprobe, media)
    report = {
        "stock_version": versions, "arms": list(binaries),
        "clock": "stock-cli",
        "columns": {"mux_input": ["stream", "pts", "dts", "duration", "size"],
                    "demux": ["stream", "pts", "dts", "duration", "size", "flags"],
                    "frames": ["display_pts", "picture_type"]},
        "source": {p.name: {"streams": [{k: v for k, v in s.items() if k != "extradata"} for s in obs["streams"]],
                            "demux": timeline(obs), "demux_nofill": timeline(probe(ffprobe, p, nofill=True))}
                   for p, obs in sources.items()},
        "cases": successes(ffmpeg, ffprobe, work, media, sources, binaries),
        "leading_nonkey": leading_nonkey(ffmpeg, ffprobe, work, media[4], media[7], binaries),
        "missing_dts": missing_dts(ffmpeg, ffprobe, work, binaries),
        "backward_audio": backward_audio(ffmpeg, ffprobe, work, media[0], media[6], binaries),
        "refusals": refusals(ffmpeg, ffprobe, work, media, binaries),
    }
    if args.app:
        out = work / "production diagnostics control.mkv"
        prod = good([args.app, *arguments(media[0], out, "0:a:0")], env=environment("diagnostic", "header:1"))
        assert b"VIVE_REMUX" not in prod.stderr, prod.stderr
        compare_output("release ignores diagnostic fault", probe(ffprobe, out), probe(ffprobe, work / "audio-first stock.mkv"))
        report["release_ignores_test_hooks"] = True
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True, help="directory with unmodified n8.1.1 ffmpeg and ffprobe")
    p.add_argument("--app", type=Path, help="built release command")
    p.add_argument("--diagnostic", type=Path, help="built hook-enabled command")
    p.add_argument("--work", type=Path, help="keep generated media in a new run directory below this path")
    p.add_argument("--report", type=Path, help="write timelines, outcomes, and diagnostic counters as JSON")
    args = p.parse_args()
    if args.work:
        args.work.mkdir(parents=True, exist_ok=True)
        work = Path(tempfile.mkdtemp(dir=args.work, prefix="run-"))
        record = campaign(args, work)
        print(f"Generated media: {work}")
    else:
        with tempfile.TemporaryDirectory(prefix="vive-remux-") as work:
            record = campaign(args, Path(work))
    if args.report:
        args.report.write_text(json.dumps(record, separators=(",", ":")) + "\n")
    accepted = len(record["cases"]) + len(record["leading_nonkey"]["outputs"]) + 2
    print(f"Passed {accepted} copy cases across {', '.join(record['arms'])}; "
          f"refusals/injections per arm: {[(k, len(v)) for k, v in record['refusals'].items()]}")


if __name__ == "__main__":
    main()
