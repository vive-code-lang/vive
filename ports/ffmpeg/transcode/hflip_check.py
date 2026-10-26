"""Compare the public -vf hflip command with stock FFmpeg and a pixel-coordinate oracle."""
import argparse
from collections import Counter
import errno
import json
import os
from pathlib import Path
import platform
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import (REVISION, STOCK, build_program, check_trace, compare_bytes, make_fixtures,
                   oracle, output, probe, run, test_env, verify_reference)


def planes(layout, w, h):
    if layout == "rgb24":
        return [(w, h, 3)]
    return [(w, h, 1)] + [((w + 1) // 2, (h + 1) // 2, 1)] * 2


def reflected(frame, layout, w, h):
    """For each destination (x,y), sample the entire source pixel at (width-1-x,y)."""
    result, start = bytearray(), 0
    for width, height, unit in planes(layout, w, h):
        for y in range(height):
            for x in range(width):
                offset = start + (y * width + width - 1 - x) * unit
                result.extend(frame[offset:offset + unit])
        start += width * height * unit
    assert len(result) == start == len(frame)
    return bytes(result)


def bottom_up(stock, root):
    """A genuine raw QuickTime track with signed RGB stride and nonzero row padding."""
    w, h = 5, 3
    movie = root / "bottom-up.mov"
    frames = [bytes((31 * i + 19 * t + 5) & 255 for i in range(w * h * 3)) for t in range(3)]
    output([stock / "ffmpeg", "-v", "error", "-f", "rawvideo", "-pix_fmt", "rgb24", "-s", "5x3",
            "-i", "pipe:0", "-c:v", "rawvideo", "-threads", "1", movie], data=b"".join(frames))
    packets = probe(stock, movie, "packet=pos,size")["packets"]
    assert len(packets) == len(frames)
    data = bytearray(movie.read_bytes())
    for t, (packet, frame) in enumerate(zip(packets, frames)):
        pos, size = int(packet["pos"]), int(packet["size"])
        assert size == 16 * h
        for y in range(h):
            src = (h - y - 1) * w * 3
            data[pos + y * 16:pos + (y + 1) * 16] = frame[src:src + 15] + bytes([0xe0 + 3 * t + y])
    # FFmpeg's raw decoder recognizes the BottomUp codec extradata. The stock-generated
    # movie has one sample description, with moov after mdat so packet offsets stay valid.
    child = struct.pack(">I4s", 17, b"glbl") + b"BottomUp\0"
    raw = data.index(b"raw ") - 4
    end = raw + struct.unpack_from(">I", data, raw)[0]
    assert data.index(b"mdat") < data.index(b"moov")
    for atom in (b"moov", b"trak", b"mdia", b"minf", b"stbl", b"stsd", b"raw "):
        at = data.index(atom) - 4
        struct.pack_into(">I", data, at, struct.unpack_from(">I", data, at)[0] + len(child))
    data[end:end] = child
    movie.write_bytes(data)
    stream, = probe(stock, movie, "stream=codec_name,pix_fmt,extradata_size")["streams"]
    assert stream == {"codec_name": "rawvideo", "pix_fmt": "rgb24", "extradata_size": 9}, stream
    return movie, "rgb24", w, h, frames


def raw_chroma(stock, root):
    w, h = 5, 5
    frames = [bytes((t * 19 + p * 67 + y * 13 + x * 7) & 255
                    for p, (width, height, _) in enumerate(planes("yuv420p", w, h))
                    for y in range(height) for x in range(width)) for t in range(3)]
    movie = root / "odd-chroma.nut"
    output([stock / "ffmpeg", "-v", "error", "-f", "rawvideo", "-pix_fmt", "yuv420p", "-s", "5x5",
            "-r", "3", "-i", "pipe:0", "-c:v", "copy", "-f", "nut", movie], data=b"".join(frames))
    return movie, "yuv420p", w, h, frames


def sources(stock, root):
    inputs, rgb, meta = make_fixtures(stock, root)
    decoded = oracle(stock, inputs, rgb, meta)
    return {"qtrle": (*inputs["qtrle"], 37, 23, rgb),
            "mpeg4": (*inputs["mpeg4"], 35, 23, decoded["mpeg4"]),
            "odd_chroma": raw_chroma(stock, root), "bottom_up": bottom_up(stock, root)}, meta


def command(exe, path, layout, *, vf="hflip", stock=False, piped=False, dest="-", limit=None,
            hooks=False, fail=None, stdout=subprocess.PIPE):
    args = [exe]
    if stock:
        args += ["-nostdin", "-v", "error", "-xerror", "-threads", "1", "-filter_threads", "1"]
    args += ["-i", ("pipe:0" if stock else "-") if piped else path, "-map", "0:v:0"]
    if vf is not None:
        args += ["-vf", vf]
    args += ["-pix_fmt", layout]
    if stock:
        args += ["-fps_mode", "passthrough", "-threads", "1"]
    if limit is not None:
        args += ["-frames:v", str(limit)]
    args += ["-f", "rawvideo", "pipe:1" if stock and dest == "-" else dest]
    return run(args, data=path.read_bytes() if piped else None, env=test_env(hooked=hooks, fail=fail), stdout=stdout)


def trace(stderr, layout, w, h, *, filtered=True, fail=None):
    """Account for every checked row on its live frame, then check the base resource transitions."""
    order = [p for p, (_, height, _) in enumerate(planes(layout, w, h)) for _ in range(height)] if filtered else []
    base, seen = [], Counter()
    active, done = None, 0
    for line in stderr.splitlines(keepends=True):
        if line.startswith(b"VIVE_TRANSCODE "):
            _, action, site, handle, value = line.split()
            if (action, site) == (b"filter", b"row"):
                plane = int(value)
                assert active == handle and done < len(order) and plane == order[done], line
                done += 1
                seen[plane] += 1
                continue
            if (action, site) == (b"receive", b"ok"):
                assert active is None
                active, done = handle, 0
            if action == b"write":
                assert active is not None and done == len(order), (line, done, len(order))
            if (action, site) == (b"unref", b"frame"):
                assert active == handle, line
                active = None
        base.append(line)
    assert active is None
    custody = check_trace(b"".join(base), fail)
    return {k: v for k, v in {"filter_rows_by_plane": dict(seen), **custody}.items() if v}


def admitted(stock, programs, media, root):
    cases = {}
    for name, (path, layout, w, h, frames) in media.items():
        flips = [reflected(f, layout, w, h) for f in frames]
        assert all(a != b for a, b in zip(frames, flips)), name
        configs = [("file", None, False, False, True), ("no_filter", None, False, False, False),
                   ("one_file", 1, False, True, True)]
        if name in ("qtrle", "mpeg4"):
            configs += [("stdin_file", None, True, True, True), ("zero", 0, True, False, True),
                        ("first_four", 4, False, False, True), ("all_but_last", len(frames) - 1, False, False, True)]
        for case, limit, pipe_in, file_out, use_filter in configs:
            label = f"{name}_{case}"
            expected = b"".join((flips if use_filter else frames)[:limit])
            for mode, exe in (("stock", stock / "ffmpeg"), *programs.items()):
                dest = root / f"{label}-{mode}.raw" if file_out else "-"
                result = command(exe, path, layout, stock=mode == "stock", hooks=mode == "diagnostic",
                                 piped=pipe_in, dest=dest, limit=limit, vf="hflip" if use_filter else None)
                assert result.returncode == 0, (label, mode, result.stderr)
                actual = dest.read_bytes() if file_out else result.stdout
                if file_out:
                    assert not result.stdout
                compare_bytes(f"{label} {mode}", actual, expected)
                if mode == "diagnostic":
                    observed = trace(result.stderr, layout, w, h, filtered=use_filter)
            cases[label] = {"frames": len(frames[:limit]), "bytes": len(expected), "trace": observed}
    for name in ("qtrle", "mpeg4"):
        full = cases[name + "_file"]["trace"]
        assert full["read_eof"] == full["flush_ok"] == full["receive_eof"] == 1
        assert full["send_again"] >= full["retried_ok"] > 0 and not full.get("unsent_after_again")
        zero = cases[name + "_zero"]["trace"]
        assert not zero.get("reads_by_stream") and not zero.get("receive_ok"), zero
    assert cases["mpeg4_file"]["trace"]["frames_after_flush"] == 1
    assert cases["bottom_up_file"]["trace"]["native_line_sizes"] == [-16]
    return cases


def rejected(stock, programs, media, root):
    cases = {}
    path, layout, w, h, rgb = media["qtrle"]
    prefix = b"".join(reflected(f, layout, w, h) for f in rgb[:5])
    for label, inp, graph, expected, stock_fails in (
            ("empty", root / "empty", "hflip", b"", True),
            ("missing_video", root / "stereo.wav", "hflip", b"", True),
            ("truncated_header", root / "truncated-header.mov", "hflip", b"", True),
            ("truncated_packet", root / "truncated-packet.mov", "hflip", prefix, True),
            ("native_argb", root / "alpha.mov", "hflip", b"", False),
            ("different_filter", path, "vflip", b"", False),
            ("filter_chain", path, "hflip,hflip", b"", False)):
        ref = command(stock / "ffmpeg", inp, layout, stock=True, vf=graph)
        assert (ref.returncode != 0) == stock_fails, (label, ref.stderr)
        if stock_fails:
            compare_bytes(label + " stock", ref.stdout, expected)
        for mode, exe in programs.items():
            res = command(exe, inp, layout, vf=graph, hooks=mode == "diagnostic")
            assert res.returncode > 0, (label, mode, res.stderr)
            compare_bytes(label, res.stdout, expected)
            if mode == "diagnostic":
                obs = trace(res.stderr, layout, w, h)
        cases[label] = {"bytes": len(expected), "stock_status": ref.returncode, "vive_status": res.returncode, "trace": obs}
    for label, limit in (("closed_pipe", None), ("closed_pipe_one_frame", 1)):
        for mode, exe in programs.items():
            reader, writer = os.pipe()
            os.close(reader)
            try:
                res = command(exe, path, layout, hooks=mode == "diagnostic", stdout=writer, limit=limit)
            finally:
                os.close(writer)
            assert res.returncode == 1, (label, mode, res.returncode, res.stderr)
            if mode == "diagnostic":
                obs = trace(res.stderr, layout, w, h)
                assert obs["filter_rows_by_plane"][0] >= h
                if limit == 1:
                    assert obs.get("output_close_status") == -errno.EPIPE or not obs.get("stdio_bytes"), obs
        cases[label] = {"vive_status": res.returncode, "trace": obs}
    return cases


def injected(programs, media):
    cases = {}
    # Fail during RGB, during the first chroma plane, and in the second decoded frame.
    for name, target, published in (("qtrle", 2, 0), ("odd_chroma", 7, 0), ("mpeg4", 49, 1)):
        path, layout, w, h, frames = media[name]
        fail = f"hflip_row:{target}"
        expected = b"".join(reflected(f, layout, w, h) for f in frames[:published])
        res = command(programs["diagnostic"], path, layout, hooks=True, fail=fail)
        assert res.returncode == 1, (name, fail, res.stderr)
        compare_bytes(name + " interrupted row", res.stdout, expected)
        obs = trace(res.stderr, layout, w, h, fail=fail)
        assert sum(obs["filter_rows_by_plane"].values()) == target - 1, obs
        cases[f"{name}_{target}"] = {"injection": fail, "frames_published": published, "trace": obs}
    # With no filter selected, the same diagnostic executable must never visit a filter row.
    path, layout, w, h, frames = media["qtrle"]
    bypass = command(programs["diagnostic"], path, layout, vf=None, hooks=True, fail="hflip_row:1")
    assert bypass.returncode == 0 and not trace(bypass.stderr, layout, w, h, filtered=False).get("filter_rows_by_plane")
    compare_bytes("unfiltered bypass", bypass.stdout, b"".join(frames))
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg-build", type=Path, default=STOCK.parent / "vive")
    parser.add_argument("--stock-build", type=Path, default=STOCK)
    parser.add_argument("--public", type=Path, help="prebuilt public vive-ffmpeg")
    parser.add_argument("--diagnostic", type=Path, help="prebuilt vive-ffmpeg with transcode test hooks")
    parser.add_argument("--source-revision", help="Git revision used for the client binaries")
    parser.add_argument("--sanitize", action="store_true", help="build or require ASan/UBSan for both clients")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    stock = args.stock_build.resolve()
    version = verify_reference(stock / "ffmpeg")
    assert "--enable-libvive-" not in "\n".join(version), "the filter oracle requires a stock binary"
    with TemporaryDirectory(prefix="vive-hflip-check-") as directory:
        root = Path(directory)
        programs = {"public": args.public or build_program(root / "public", args.ffmpeg_build, False, args.sanitize),
                    "diagnostic": args.diagnostic or build_program(root / "diagnostic", args.ffmpeg_build, True, args.sanitize)}
        if args.sanitize:
            for executable in programs.values():
                symbols = output(["nm", "-u", executable])
                assert b"asan_init" in symbols and b"ubsan_handle_" in symbols, executable
        media, meta = sources(stock, root)
        good = admitted(stock, programs, media, root)
        bad = rejected(stock, programs, media, root)
        faults = injected(programs, media)
    report = {"client_revision": args.source_revision, "ffmpeg_revision": REVISION, "stock_version": version[0],
              "system": platform.system(), "architecture": platform.machine(),
              "sanitizers_on_client": ["address", "undefined"] if args.sanitize else [],
              "qtrle_packet_kinds": meta["qtrle"]["packet_kinds"], "mpeg4_picture_types": meta["mpeg4"]["picture_types"],
              "fixtures": {name: {"format": layout, "width": w, "height": h, "frames": len(frames),
                                    "frame_bytes": len(frames[0])} for name, (_, layout, w, h, frames) in media.items()},
              "comparisons": good, "real_rejections": bad, "injected_filter_refusals": faults}
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(good)} byte comparisons, {len(bad)} real rejections, {len(faults)} injected row refusals")


if __name__ == "__main__":
    main()
