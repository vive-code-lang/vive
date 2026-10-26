"""Qualify the public linked vive-ffmpeg rawvideo transcode against pinned stock FFmpeg."""
import argparse
from collections import Counter
import errno
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
from tempfile import TemporaryDirectory
import wave

PORT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PORT))
from fixtures import compare_bytes, verify_reference
from reference import CACHE, REVISION
from qtrle_check import movie_frames

STOCK = CACHE / "vive-media-twelve-builtin/stock"


def run(argv, *, data=None, env=None, stdout=subprocess.PIPE):
    result = subprocess.run(argv, input=data, stdout=stdout, stderr=subprocess.PIPE, env=env, timeout=30)
    assert all(marker not in result.stderr for marker in
               (b"ERROR: AddressSanitizer", b"ERROR: LeakSanitizer", b"runtime error:")), result.stderr
    return result


def output(argv, **kwargs):
    result = run(argv, **kwargs)
    if result.returncode:
        raise AssertionError(f"{argv} exited {result.returncode}: {result.stderr.decode(errors='replace')}")
    return result.stdout


def probe(stock, path, entries, *options):
    return json.loads(output([stock / "ffprobe", "-v", "error", *options, "-show_entries", entries,
                              "-of", "json", path]))


def make_fixtures(stock, root):
    encode = [stock / "ffmpeg", "-nostdin", "-y", "-v", "error", "-xerror", "-threads", "1"]
    # Put audio at index zero so selecting v:0 requires inspecting stream types.
    stereo = root / "stereo.wav"
    with wave.open(str(stereo), "wb") as audio:
        audio.setparams((2, 2, 8000, 0, "NONE", "uncompressed"))
        audio.writeframes(bytes((i * 29) & 255 for i in range(4 * 8000)))
    width, height = 37, 23
    rgb = movie_frames(width, height)
    qtrle = root / "animation.mov"
    output([*encode, "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", f"{width}x{height}", "-r", "13",
            "-i", "pipe:0", "-i", stereo, "-map", "1:a:0", "-map", "0:v:0", "-c:a", "pcm_s16le",
            "-c:v", "qtrle", "-pix_fmt", "rgb24", "-g", "5", "-threads", "1",
            "-movflags", "+faststart", qtrle], data=b"".join(rgb))
    info = probe(stock, qtrle, "stream=index,codec_name,pix_fmt,width,height:packet=stream_index,pos,size,flags")
    assert [s["codec_name"] for s in info["streams"]] == ["pcm_s16le", "qtrle"], info["streams"]
    movie = qtrle.read_bytes()
    videos = [p for p in info["packets"] if p["stream_index"] == 1]
    kinds = []
    for p in videos:
        pos, size = int(p["pos"]), int(p["size"])
        packet = movie[pos:pos + size]
        if size < 8:
            kinds.append("duplicate")
        elif int.from_bytes(packet[4:6], "big") & 8:
            kinds.append("partial-line delta")
        else:
            kinds.append("key" if "K" in p["flags"] else "full-line delta")
    assert len(kinds) == len(rgb) and kinds.count("key") >= 2 and kinds.count("duplicate") >= 2
    assert "partial-line delta" in kinds and info["packets"][0]["stream_index"] == 0, kinds
    argb = root / "alpha.mov"
    alpha_pixels = b"".join(b"\xe7" + rgb[0][i:i + 3] for i in range(0, len(rgb[0]), 3))
    output([*encode, "-f", "rawvideo", "-pix_fmt", "argb", "-s", f"{width}x{height}", "-i", "pipe:0",
            "-c:v", "qtrle", "-pix_fmt", "argb", "-threads", "1", argb], data=alpha_pixels)
    alpha_stream, = probe(stock, argb, "stream=codec_name,pix_fmt")["streams"]
    assert alpha_stream == {"codec_name": "qtrle", "pix_fmt": "argb"}, alpha_stream

    # The lossy oracle is decoded stock output. Odd dimensions exercise ceiling-divided chroma.
    w, h, frames = 35, 23, 12
    size = w * h + 2 * ((w + 1) // 2) * ((h + 1) // 2)
    raw = b"".join(bytes((x * 7 + (x // w) * 13 + t * 29) & 255 for x in range(size)) for t in range(frames))
    reordered = root / "reordered.mp4"
    output([*encode, "-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", f"{w}x{h}", "-r", "12",
            "-i", "pipe:0", "-c:v", "mpeg4", "-q:v", "4", "-bf", "2", "-g", "12", "-threads", "1",
            "-movflags", "+faststart", reordered], data=raw)
    packets = probe(stock, reordered, "packet=pts,dts:stream=codec_name,has_b_frames,width,height,pix_fmt")
    sequence = probe(stock, reordered, "packet=pts:frame=pict_type,best_effort_timestamp",
                     "-threads", "1")["packets_and_frames"]
    display = [e for e in sequence if e["type"] == "frame"]
    types = [f["pict_type"] for f in display]
    stream, = packets["streams"]
    assert stream["width"] == w and stream["height"] == h and stream["pix_fmt"] == "yuv420p", stream
    assert stream["codec_name"] == "mpeg4" and stream["has_b_frames"] > 0 and "B" in types and len(types) == frames
    assert any(p["pts"] != p["dts"] for p in packets["packets"])
    assert [f["best_effort_timestamp"] for f in display] == sorted(p["pts"] for p in packets["packets"])
    last_packet = max(i for i, e in enumerate(sequence) if e["type"] == "packet")
    tail_pts = [e["best_effort_timestamp"] for e in sequence[last_packet + 1:]]
    assert len(tail_pts) == 2 and tail_pts[0] == sequence[last_packet]["pts"] < tail_pts[1]

    (root / "empty").write_bytes(b"")
    (root / "garbage").write_bytes(b"this is not a movie\x00\xff")
    (root / "truncated-header.mov").write_bytes(movie[:32])
    # Cut a later real video packet in its payload, after whole frames have been demuxed.
    cut_packet = next(p for p in videos[1:] if "K" in p["flags"] and int(p["size"]) > 128)
    cut = int(cut_packet["pos"]) + int(cut_packet["size"]) // 2
    (root / "truncated-packet.mov").write_bytes(movie[:cut])
    metadata = {
        "qtrle": {"streams": info["streams"], "packet_kinds": kinds, "packets": len(info["packets"]),
                  "frame_bytes": len(rgb[0]), "partial_file_cut_at": cut},
        "unsupported_native": alpha_stream,
        "mpeg4": {"stream": stream, "packet_pts_dts": [[p["pts"], p["dts"]] for p in packets["packets"]],
                  "picture_types": types, "frame_bytes": size, "stock_frame_pts_after_last_packet": tail_pts},
    }
    return {"qtrle": (qtrle, "rgb24"), "mpeg4": (reordered, "yuv420p")}, rgb, metadata


def transcode(exe, path, layout, *, limit=None, stock=False, piped=False, dest="-", env=None, stdout=subprocess.PIPE):
    args = [exe]
    if stock:
        args += ["-nostdin", "-v", "error", "-xerror", "-threads", "1"]
    args += ["-i", ("pipe:0" if stock else "-") if piped else path, "-map", "0:v:0", "-pix_fmt", layout]
    if stock:
        args += ["-fps_mode", "passthrough", "-threads", "1"]
    if limit is not None:
        args += ["-frames:v", str(limit)]
    args += ["-f", "rawvideo", "pipe:1" if stock and dest == "-" else dest]
    return run(args, data=path.read_bytes() if piped else None, env=env, stdout=stdout)


def oracle(stock, inputs, rgb, metadata):
    decoded = {}
    for name, (path, layout) in inputs.items():
        result = transcode(stock / "ffmpeg", path, layout, stock=True)
        assert result.returncode == 0, result.stderr
        data = result.stdout
        frame_bytes = metadata[name]["frame_bytes"]
        frames = [data[i:i + frame_bytes] for i in range(0, len(data), frame_bytes)]
        assert len(frames) == (len(rgb) if name == "qtrle" else len(metadata["mpeg4"]["picture_types"]))
        assert all(len(frame) == frame_bytes for frame in frames)
        if name == "qtrle":
            compare_bytes("lossless stock RGB vs authored pixels", data, b"".join(rgb))
        else:
            assert len(set(frames)) == len(frames), "the last MPEG-4 frames must be distinguishable"
        decoded[name] = frames
    return decoded


def test_env(*, hooked=False, fail=None):
    env = {k: v for k, v in os.environ.items() if not k.startswith("VIVE_TRANSCODE_")}
    env["UBSAN_OPTIONS"] = "halt_on_error=1:print_stacktrace=1"
    if hooked:
        env["VIVE_TRANSCODE_TRACE"] = "1"
    if fail:
        env["VIVE_TRANSCODE_FAIL"] = fail
    return env


def check_trace(stderr, fail=None):
    """Verify the native shell, its current payload and any retained send across EAGAIN."""
    counts, streams, acquired = Counter(), Counter(), Counter()
    strides = set()
    close_status = None
    live = {}
    packet_stream = None
    accepted = waiting = progress = frame = written = flushed = False
    rejected = []
    for line in stderr.decode(errors="replace").splitlines():
        if not line.startswith("VIVE_TRANSCODE "):
            continue
        _, action, site, raw_handle, raw_value = line.split()
        handle, value = int(raw_handle, 16), int(raw_value)
        counts[f"{action}_{site}"] += 1
        assert action != "dirty", line
        if action == "acquire":
            assert handle and site not in live, line
            acquired[site] += 1
            live[site] = handle
        elif action == "release":
            assert live.pop(site) == handle, line
            if site == "output":
                close_status = value
            if site == "packet":
                assert packet_stream is None, line
            if site == "frame":
                assert not frame, line
        elif action == "reject":
            rejected.append(f"{site}:{value}")
        elif action == "native":
            assert site == "decoder" and live[site] == handle, line
        elif action == "read":
            assert live["packet"] == handle and packet_stream is None, line
            if site == "ok":
                packet_stream = value
                streams[value] += 1
                accepted = waiting = progress = False
        elif action == "send":
            assert live["packet"] == handle and packet_stream is not None and not accepted, line
            if waiting:
                assert progress, line
            if site == "again":
                assert value == -errno.EAGAIN, line
                waiting, progress = True, False
            elif site == "ok":
                assert value == 0, line
                counts["retries_accepted"] += int(waiting)
                accepted = True
        elif action == "receive":
            assert live["frame"] == handle and not frame, line
            if site == "again":
                assert value == -errno.EAGAIN and not flushed, line
            elif site == "ok":
                assert value == 0, line
                frame, written, progress = True, False, True
                counts["frames_after_flush"] += int(flushed)
            elif site == "eof":
                assert flushed, line
        elif action == "flush":
            assert live["decoder"] == handle and not flushed and counts["read_eof"], line
            if site == "ok":
                flushed = True
        elif action == "write":
            assert live["output"] == handle and frame and not written, line
            written = True
            counts["bytes_written"] += value
        elif action == "layout":
            assert site == "stride" and handle == live["frame"] and frame, line
            strides.add(value)
        elif action == "unref":
            assert live[site] == handle, line
            if site == "packet":
                assert packet_stream is not None, line
                counts["unsent_after_again"] += int(waiting and not accepted)
                packet_stream = None
            else:
                assert site == "frame" and frame, line
                frame = False
        else:
            assert action == "invalid" and site == "packet" and live[site] == handle, line
    assert not live and packet_stream is None and not frame, (live, packet_stream, frame)
    assert rejected == ([fail] if fail else []), (fail, rejected)
    return {"handles_acquired_and_released": dict(acquired), "reads_by_stream": dict(streams),
            "send_ok": counts["send_ok"], "send_again": counts["send_again"], "retried_ok": counts["retries_accepted"],
            "unsent_after_again": counts["unsent_after_again"], "receive_again": counts["receive_again"],
            "receive_ok": counts["receive_ok"], "stdio_bytes": counts["bytes_written"], "read_eof": counts["read_eof"],
            "flush_ok": counts["flush_ok"], "flush_again": counts["flush_again"], "frames_after_flush": counts["frames_after_flush"],
            "receive_eof": counts["receive_eof"], "native_line_sizes": sorted(strides), "output_close_status": close_status}


def successes(stock, programs, inputs, decoded, root):
    cases = {}
    for name, (path, layout) in inputs.items():
        frames = decoded[name]
        for label, limit, pipe_in, file_out in (
            ("file", None, False, False), ("stdin_file", None, True, True),
            ("zero", 0, False, True), ("one_stdin", 1, True, False), ("first_four", 4, False, False),
            ("all_but_last", len(frames) - 1, True, False), ("above_count", len(frames) + 1, False, False),
        ):
            case = f"{name}_{label}"
            wanted = b"".join(frames[:limit])
            for mode, exe in (("stock", stock / "ffmpeg"), *programs.items()):
                dest = root / f"{case}-{mode}.raw" if file_out else "-"
                result = transcode(exe, path, layout, stock=mode == "stock", limit=limit, piped=pipe_in,
                                   dest=dest, env=test_env(hooked=mode == "diagnostic"))
                assert result.returncode == 0, (case, mode, result.stderr)
                data = dest.read_bytes() if file_out else result.stdout
                if file_out:
                    assert not result.stdout, (case, mode)
                compare_bytes(f"{case} {mode}", data, wanted)
                if mode == "diagnostic":
                    counts = check_trace(result.stderr)
            cases[case] = {"frames": len(frames[:limit]), "bytes": len(wanted), "trace": counts}
    # v:0 must still win when a different video stream has the default disposition.
    alternates = root / "alternate.mov"
    output([stock / "ffmpeg", "-nostdin", "-v", "error", "-xerror", "-i", inputs["qtrle"][0],
            "-i", inputs["mpeg4"][0], "-map", "0:a", "-map", "0:v", "-map", "1:v", "-c", "copy",
            "-disposition:v:0", "0", "-disposition:v:1", "default", "-movflags", "+faststart", alternates])
    tracks = probe(stock, alternates, "stream=codec_name:stream_disposition=default")["streams"]
    assert [(s["codec_name"], s["disposition"]["default"]) for s in tracks[1:]] == [("qtrle", 0), ("mpeg4", 1)], tracks
    wanted = b"".join(decoded["qtrle"])
    for mode, exe in (("stock", stock / "ffmpeg"), *programs.items()):
        result = transcode(exe, alternates, "rgb24", stock=mode == "stock", env=test_env(hooked=mode == "diagnostic"))
        assert result.returncode == 0, (mode, result.stderr)
        compare_bytes("first video despite second video default", result.stdout, wanted)
        if mode == "diagnostic":
            counts = check_trace(result.stderr)
            assert set(counts["reads_by_stream"]) == {0, 1, 2} and counts["send_ok"] == len(decoded["qtrle"]), counts
    cases["first_video_of_two"] = {"tracks": tracks, "frames": len(decoded["qtrle"]), "bytes": len(wanted), "trace": counts}
    return cases


def check_schedule(cases, meta):
    for name, video_index in (("qtrle", 1), ("mpeg4", 0)):
        complete = cases[name + "_file"]["trace"]
        reads = complete["reads_by_stream"]
        assert reads[video_index] == complete["send_ok"] == cases[name + "_file"]["frames"], (name, complete)
        assert complete["read_eof"] == complete["flush_ok"] == complete["receive_eof"] == 1, (name, complete)
        # Some packets need multiple successful receives before the decoder accepts the retry.
        assert complete["send_again"] >= complete["retried_ok"] > 0 and not complete["unsent_after_again"], (name, complete)
        assert complete["receive_again"] > 0, (name, complete)
        assert complete["stdio_bytes"] == cases[name + "_file"]["bytes"]
        assert complete["receive_ok"] == complete["send_ok"]
        if name == "qtrle":
            assert reads[0] > 0 and sum(reads.values()) == meta[name]["packets"], complete
        else:
            assert complete["frames_after_flush"] > 0, complete
        zero = cases[name + "_zero"]["trace"]
        assert not any((zero["reads_by_stream"], zero["send_ok"], zero["receive_ok"], zero["flush_ok"])), zero
        for label in ("one_stdin", "first_four"):
            partial = cases[f"{name}_{label}"]["trace"]
            assert not partial["read_eof"] and not partial["flush_ok"], partial
            assert partial["stdio_bytes"] == cases[f"{name}_{label}"]["bytes"]


def rejections(stock, programs, inputs, decoded, root):
    cases = {}
    qtrle, rgb = inputs["qtrle"]
    mpeg4, yuv = inputs["mpeg4"]
    for label, path, layout, stock_must_refuse in (
            ("missing_input", root / "absent.mov", rgb, True), ("empty", root / "empty", rgb, True),
            ("garbage", root / "garbage", rgb, True), ("truncated_header", root / "truncated-header.mov", rgb, True),
            ("truncated_packet", root / "truncated-packet.mov", rgb, True), ("no_video", root / "stereo.wav", rgb, True),
            ("request_gray", qtrle, "gray", False), ("rgb_to_yuv", qtrle, yuv, False), ("yuv_to_rgb", mpeg4, rgb, False),
            ("native_argb", root / "alpha.mov", rgb, False)):
        ref = transcode(stock / "ffmpeg", path, layout, stock=True)
        assert (ref.returncode != 0) == stock_must_refuse, (label, ref.returncode, ref.stderr)
        if label == "truncated_packet":
            assert 0 < len(ref.stdout) < len(b"".join(decoded["qtrle"]))
        for mode, exe in programs.items():
            result = transcode(exe, path, layout, env=test_env(hooked=mode == "diagnostic"))
            assert result.returncode > 0, (label, mode, result.returncode, result.stderr)
            if label == "truncated_packet":
                # This damaged packet follows five valid pictures already accepted by the decoder.
                compare_bytes(label + " stock", ref.stdout, b"".join(decoded["qtrle"][:5]))
                compare_bytes(label + " checked", result.stdout, ref.stdout)
            else:
                assert not result.stdout, (label, mode, len(result.stdout))
            if mode == "diagnostic":
                counts = check_trace(result.stderr)
        cases[label] = {"stock_status": ref.returncode, "stock_bytes": len(ref.stdout),
                        "vive_status": result.returncode, "vive_bytes": len(result.stdout), "trace": counts}
    for label, limit in (("negative_limit", -1), ("overflowing_limit", 1 << 64)):
        for mode, exe in programs.items():
            result = transcode(exe, qtrle, rgb, limit=limit, env=test_env(hooked=mode == "diagnostic"))
            assert result.returncode > 0 and not result.stdout, label
            if mode == "diagnostic":
                counts = check_trace(result.stderr)
        cases[label] = {"vive_status": result.returncode, "trace": counts}
    for label in ("directory_sink", "closed_pipe", "closed_pipe_one_frame"):
        for mode, exe in programs.items():
            env = test_env(hooked=mode == "diagnostic")
            if label == "directory_sink":
                result = transcode(exe, qtrle, rgb, dest=root, env=env)
            else:
                reader, writer = os.pipe()
                os.close(reader)
                try:
                    limit = 1 if label == "closed_pipe_one_frame" else None
                    result = transcode(exe, qtrle, rgb, limit=limit, stdout=writer, env=env)
                finally:
                    os.close(writer)
            # A default SIGPIPE disposition exits by signal, bypassing the checked cleanup path.
            assert result.returncode > 0, (label, mode, result.returncode, result.stderr)
            if mode == "diagnostic":
                counts = check_trace(result.stderr)
                if label == "closed_pipe_one_frame":
                    # libc can buffer this short frame until fclose. Both real EPIPE paths must propagate.
                    assert counts["output_close_status"] == -errno.EPIPE or counts["stdio_bytes"] == 0, counts
        cases[label] = {"vive_status": result.returncode, "trace": counts}
    return cases


def refusals(programs, path, layout, frames):
    results = {}
    reference = b"".join(frames)
    for site in ("input_open:1", "input_streams:1", "stream_video:2", "decoder_alloc:1", "decoder_params:1",
                 "decoder_open:1", "output_open:1", "packet_alloc:1", "frame_alloc:1", "read:3", "send:4",
                 "receive:1", "write:2", "frame_unref:2", "packet_unref:2", "flush:1", "frame_free:1",
                 "packet_free:1", "output_close:1", "decoder_close:1", "input_close:1"):
        result = transcode(programs["diagnostic"], path, layout, env=test_env(hooked=True, fail=site))
        assert result.returncode == 1, (site, result.returncode, result.stderr)
        counts = check_trace(result.stderr, site)
        n, partial = divmod(len(result.stdout), len(frames[0]))
        assert not partial and result.stdout == reference[:len(result.stdout)], site
        if site == "write:2":
            assert n == 1
        if site == "frame_unref:2":
            assert n == 2
        if site.split(":")[0] in {"frame_free", "packet_free", "output_close", "decoder_close", "input_close"}:
            assert n == len(frames), site
        results[site] = {"frames_published": n, "trace": counts}
    release = transcode(programs["public"], path, layout, env=test_env(hooked=True, fail="write:2"))
    assert release.returncode == 0 and b"VIVE_TRANSCODE " not in release.stderr, release.stderr
    compare_bytes("production binary excludes diagnostics", release.stdout, reference)
    return results


def build_program(directory, ffmpeg, hooks, sanitize):
    command = [sys.executable, PORT / "build.py", "--ffmpeg-build", ffmpeg, "--out", directory]
    if hooks:
        command.append("--transcode-test-hooks")
    if sanitize:
        command.append("--sanitize")
    subprocess.run(command, check=True)
    return directory / "vive-ffmpeg"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg-build", type=Path, default=STOCK.parent / "vive")
    parser.add_argument("--stock-build", type=Path, default=STOCK)
    parser.add_argument("--public", type=Path, help="use this prebuilt public command")
    parser.add_argument("--diagnostic", type=Path, help="use this prebuilt test-hook command")
    parser.add_argument("--source-revision", help="Git revision used for the linked client in this run")
    parser.add_argument("--sanitize", action="store_true", help="build or require ASan/UBSan instrumented clients")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    stock = args.stock_build.resolve()
    banner = verify_reference(stock / "ffmpeg")
    probe_version = output([stock / "ffprobe", "-version"]).decode().splitlines()[0]
    assert probe_version.startswith("ffprobe version 8.1.1 "), probe_version
    assert "--enable-libvive-" not in "\n".join(banner), "the oracle must use stock FFmpeg"
    with TemporaryDirectory(prefix="vive-transcode-check-") as temp:
        root = Path(temp)
        programs = {
            "public": args.public or build_program(root / "public", args.ffmpeg_build, False, args.sanitize),
            "diagnostic": args.diagnostic or build_program(root / "diagnostic", args.ffmpeg_build, True, args.sanitize),
        }
        if args.sanitize:
            for exe in programs.values():
                imports = output(["nm", "-u", exe])
                assert b"asan_init" in imports and b"ubsan_handle_" in imports, exe
        inputs, rgb, meta = make_fixtures(stock, root)
        frames = oracle(stock, inputs, rgb, meta)
        good = successes(stock, programs, inputs, frames, root)
        check_schedule(good, meta)
        bad = rejections(stock, programs, inputs, frames, root)
        faults = refusals(programs, *inputs["qtrle"], frames["qtrle"])
    report = {"source_revision": args.source_revision, "ffmpeg_revision": REVISION, "stock_version": banner[0],
              "stock_ffprobe_version": probe_version, "system": platform.system(),
              "architecture": platform.machine(), "library_profile": args.ffmpeg_build.parent.name + "/" + args.ffmpeg_build.name,
              "sanitizers": ["address", "undefined"] if args.sanitize else [],
              "sanitizer_scope": "Generated Vive and CLI C, with existing FFmpeg archives" if args.sanitize else None,
              "fixtures": meta, "successes": good, "rejections": bad, "injected_refusals": faults}
    if args.report:
        # Keep zero counters out of the receipt. Missing stages can be read from the handles list.
        report["trace_encoding"] = "Only nonzero counters are shown. Handles list every acquisition balanced by release."
        for table in (good, bad, faults):
            for row in table.values():
                row["trace"] = {k: v for k, v in row["trace"].items() if v}
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(good)} byte comparisons, {len(bad)} real refusals, {len(faults)} injected refusals")


if __name__ == "__main__":
    main()
