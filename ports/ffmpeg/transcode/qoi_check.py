"""Qualify the checked video-to-QOI command against stock FFmpeg and independent packet decoding."""
import argparse
from collections import Counter
from dataclasses import dataclass
import gzip
import json
import os
from pathlib import Path
import platform
import resource
import signal
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import CACHE, REVISION, build_program, compare_bytes, make_fixtures, output, probe, run, test_env, verify_reference
from hflip_check import bottom_up, reflected, trace
from flac_output_check import read_before_eof
from png_check import chunk, png

STOCK = CACHE / "vive-media-windows-builtin/stock"
FOOTER = b"\x00" * 7 + b"\x01"


@dataclass
class Packet:
    data: bytes
    rgb: bytes
    opcodes: Counter
    space: int


def decode_packets(data, w, h):
    packets = []
    pos = 0
    while pos < len(data):
        start = pos
        magic, width, height, channels, space = struct.unpack_from(">4sIIBB", data, pos)
        assert (magic, width, height, channels) == (b"qoif", w, h, 3) and space in (0, 1), (start, w, h)
        pos += 14
        rgb, kinds = bytearray(), Counter()
        index = [(0, 0, 0, 0)] * 64
        r, g, b, a = 0, 0, 0, 255
        while len(rgb) < 3 * w * h:
            tag = data[pos]
            pos += 1
            repeat = 1
            if tag == 0xfe:
                kind = "rgb"
                r, g, b = data[pos:pos + 3]
                pos += 3
            elif tag == 0xff:
                kind = "rgba"
                r, g, b, a = data[pos:pos + 4]
                pos += 4
            elif tag < 0x40:
                kind = "index"
                r, g, b, a = index[tag]
            elif tag < 0x80:
                kind = "diff"
                r = (r + ((tag >> 4) & 3) - 2) & 255
                g = (g + ((tag >> 2) & 3) - 2) & 255
                b = (b + (tag & 3) - 2) & 255
            elif tag < 0xc0:
                kind = "luma"
                low = data[pos]
                pos += 1
                dg = (tag & 63) - 32
                r, g, b = (r + dg + (low >> 4) - 8) & 255, (g + dg) & 255, (b + dg + (low & 15) - 8) & 255
            else:
                kind = "run"
                repeat = (tag & 63) + 1
            assert a == 255, (start, pos, a)
            index[(3 * r + 5 * g + 7 * b + 11 * a) % 64] = r, g, b, a
            rgb.extend(bytes((r, g, b)) * repeat)
            kinds[kind] += 1
        assert len(rgb) == 3 * w * h and data[pos:pos + 8] == FOOTER, (start, pos, len(rgb))
        pos += 8
        packets.append(Packet(data[start:pos], bytes(rgb), kinds, space))
    return packets


def argv(exe, source, *, dest="-", stock=False, flip=False, limit=None, overwrite=False, layout="rgb24"):
    args = [exe]
    if stock:
        args += ["-nostdin", "-v", "error", "-xerror", "-filter_threads", "1", "-threads", "1"]
    if overwrite:
        args.append("-y")
    args += ["-i", "pipe:0" if stock and source == "-" else source, "-map", "0:v:0"]
    if flip:
        args += ["-vf", "hflip"]
    args += ["-pix_fmt", layout]
    if stock:
        args += ["-fps_mode", "passthrough", "-threads", "1"]
    if limit is not None:
        args += ["-frames:v", str(limit)]
    return [*args, "-c:v", "qoi", "-f", "image2pipe", "pipe:1" if stock and dest == "-" else dest]


def packets_for(data, expected, w, h, label):
    frames = decode_packets(data, w, h)
    assert len(frames) == len(expected), (label, len(frames), len(expected))
    for i, (frame, wanted) in enumerate(zip(frames, expected)):
        compare_bytes(f"{label} frame {i}", frame.rgb, wanted)
    return frames


def fixtures(stock, root):
    media, frames, meta = make_fixtures(stock, root)
    path, _, width, height, bottom = bottom_up(stock, root)
    return {"qtrle": (media["qtrle"][0], 37, 23, frames), "bottom_up": (path, width, height, bottom)}, meta


def qoi_trace(stderr, w, h, *, flip=False, fail=None):
    base, encoded, strides = [], [], []
    active, entered, packet_size, refusals = None, False, None, 0
    for line in stderr.splitlines(keepends=True):
        if line.startswith(b"VIVE_TRANSCODE "):
            _, action, site, handle, value = line.split()
            if action == b"encode":
                assert handle == active, line
                if site == b"input":
                    assert not entered, line
                    entered = True
                    strides.append(int(value))
                elif site == b"refused":
                    assert entered and packet_size is None, line
                    refusals += 1
                else:
                    assert site == b"qoi" and entered and packet_size is None, line
                    packet_size = int(value)
                    assert packet_size >= 23
                    encoded.append(packet_size)
                continue
            if (action, site) == (b"receive", b"ok"):
                active, entered, packet_size = handle, False, None
            if action == b"write":
                assert active and packet_size == int(value), (packet_size, line)
            if (action, site) == (b"unref", b"frame"):
                assert handle == active, line
                active = None
        base.append(line)
    assert active is None
    return {"encoded_packet_sizes": encoded, "encoder_input_strides": sorted(set(strides)),
            "encoder_calls": len(strides), "encoder_refusals": refusals,
            **trace(b"".join(base), "rgb24", w, h, filtered=flip, fail=fail)}


def archive_stream(directory, name, data):
    directory.mkdir(parents=True, exist_ok=True)
    (directory / f"{name}.qoi.gz").write_bytes(gzip.compress(data, mtime=0))


def positives(stock, programs, media, root, retain):
    cases, full = {}, {}
    for name, (source, w, h, rgb) in media.items():
        for flip in (False, True):
            frames = [reflected(f, "rgb24", w, h) for f in rgb] if flip else rgb
            mode = "flipped" if flip else "plain"
            options = [("file", None, False, False), ("one_file", 1, False, True)]
            if name == "qtrle":
                options += [("stdin_file", None, True, True), ("zero", 0, True, False), ("first_four", 4, True, False)]
            for case, limit, piped, file_out in options:
                label = f"{name}_{mode}_{case}"
                observed = {}
                for variant, exe in (("stock", stock / "ffmpeg"), *programs.items()):
                    dest = root / f"{label}-{variant}.qoi" if file_out else "-"
                    command = argv(exe, "-" if piped else source, dest=dest, stock=variant == "stock", flip=flip, limit=limit)
                    r = run(command, data=source.read_bytes() if piped else None, env=test_env(hooked=variant == "diagnostic"))
                    assert r.returncode == 0, (label, variant, r.stderr)
                    data = dest.read_bytes() if file_out else r.stdout
                    if file_out:
                        assert not r.stdout
                    observed[variant] = packets_for(data, frames[:limit], w, h, f"{label} {variant}")
                    if variant == "diagnostic":
                        calls = qoi_trace(r.stderr, w, h, flip=flip)
                        assert calls["encoded_packet_sizes"] == [len(p.data) for p in observed[variant]], label
                    if retain and case == "file" and variant in ("stock", "public"):
                        archive_stream(retain, f"{name}-{mode}-{variant}", data)
                stock_packets, our_packets = observed["stock"], observed["public"]
                assert our_packets == observed["diagnostic"]
                assert [p.space for p in stock_packets] == [p.space for p in our_packets], label
                cases[label] = {
                    "decoded_frames_match": len(our_packets),
                    "stock_packet_sizes": [len(p.data) for p in stock_packets],
                    "checked_packet_sizes": [len(p.data) for p in our_packets],
                    "header_colorspaces": sorted({p.space for p in our_packets}),
                    "same_encoded_bytes": [s.data == p.data for s, p in zip(stock_packets, our_packets)],
                    "stock_opcodes": dict(sum((p.opcodes for p in stock_packets), Counter())),
                    "checked_opcodes": dict(sum((p.opcodes for p in our_packets), Counter())),
                    "trace": calls,
                }
                if case == "file":
                    full[name, flip] = our_packets
            if name == "bottom_up":
                assert cases[f"{name}_{mode}_file"]["trace"]["native_line_sizes"] == [-16]
                assert cases[f"{name}_{mode}_file"]["trace"]["encoder_input_strides"] == ([3 * w] if flip else [-16])
    return cases, full


def transfer_cases(stock, programs, media, root):
    source, w, h, frames = media["qtrle"]
    tagged = root / "tagged.mov"
    output([stock / "ffmpeg", "-v", "error", "-i", source, "-map", "0:v:0", "-c", "copy",
            "-movflags", "+write_colr+faststart", tagged])
    template = tagged.read_bytes()
    # Write the three 16-bit nclc fields in place. Stock's MOV muxer can replace a
    # requested transfer with "unknown"; verify what the demuxer actually reports.
    fields = template.index(b"colrnclc") + 8
    results = {}
    for trc, tag, space in (("bt709", 1, 0), ("linear", 8, 1)):
        file = root / (trc + ".mov")
        data = bytearray(template)
        struct.pack_into(">HHH", data, fields, 1, tag, 0)
        file.write_bytes(data)
        stream, = probe(stock, file, "stream=codec_name,pix_fmt,color_transfer")["streams"]
        assert stream == {"codec_name": "qtrle", "pix_fmt": "rgb24", "color_transfer": trc}, stream
        sizes, wire = {}, {}
        for mode, exe in (("stock", stock / "ffmpeg"), *programs.items()):
            r = run(argv(exe, file, stock=mode == "stock", limit=1), env=test_env(hooked=mode == "diagnostic"))
            assert r.returncode == 0, (trc, mode, r.stderr)
            packet, = packets_for(r.stdout, frames[:1], w, h, trc)
            assert packet.space == space, (trc, mode, packet.space)
            sizes[mode], wire[mode] = len(packet.data), packet.data
            if mode == "diagnostic":
                calls = qoi_trace(r.stderr, w, h)
                assert calls["encoded_packet_sizes"] == [len(packet.data)]
        results[trc] = {"header_colorspace": space, "decoded_frames_match": 1, "packet_sizes": sizes,
                        "same_encoded_bytes": wire["stock"] == wire["public"] == wire["diagnostic"], "trace": calls}
    return results


def mixed_transfers(stock, programs, root, retain):
    w, h = 5, 3
    results = {}
    for label, tags in (("unknown_first", (2, 8, 8)), ("linear_first", (8, 2, 2))):
        pattern, rgb = root / f"{label}-%02d.png", []
        for i, tag in enumerate(tags, start=1):
            image, layout, pixels, _ = png(w, h, 2, 8, 0, 0, i * 7)
            assert layout == "rgb24"
            # Each image carries its own transfer in a cICP chunk just after IHDR.
            metadata = chunk(b"cICP", bytes((1, tag, 0, 1)))
            (root / f"{label}-{i:02d}.png").write_bytes(image[:33] + metadata + image[33:])
            rgb.append(pixels)
        info = probe(stock, pattern, "frame=width,height,pix_fmt,color_transfer", "-threads", "1")["frames"]
        transfers = [f.get("color_transfer", "unknown") for f in info]
        assert transfers == ["linear" if c == 8 else "unknown" for c in tags], info
        assert all((f["width"], f["height"], f["pix_fmt"]) == (w, h, "rgb24") for f in info), info
        for flip in (False, True):
            case = label + ("_flipped" if flip else "_plain")
            wanted = [reflected(f, "rgb24", w, h) for f in rgb] if flip else rgb
            wire, headers = {}, {}
            for mode, exe in (("stock", stock / "ffmpeg"), *programs.items()):
                r = run(argv(exe, pattern, stock=mode == "stock", flip=flip), env=test_env(hooked=mode == "diagnostic"))
                assert r.returncode == 0, (case, mode, r.stderr)
                packets = packets_for(r.stdout, wanted, w, h, case)
                headers[mode] = [p.space for p in packets]
                assert headers[mode] == [int(tags[0] == 8)] * len(rgb), (case, mode, headers[mode])
                wire[mode] = [p.data for p in packets]
                if mode == "diagnostic":
                    calls = qoi_trace(r.stderr, w, h, flip=flip)
                    assert calls["encoded_packet_sizes"] == [len(p.data) for p in packets], case
                if retain and mode in ("stock", "public"):
                    archive_stream(retain, f"transfer-{case}-{mode}", r.stdout)
            results[case] = {"input_transfers": transfers, "decoded_frames_match": len(rgb),
                             "packet_width": w, "packet_height": h, "header_colorspaces": headers,
                             "stock_packet_sizes": list(map(len, wire["stock"])),
                             "checked_packet_sizes": list(map(len, wire["public"])),
                             "same_encoded_bytes": [a == b for a, b in zip(wire["stock"], wire["public"])], "trace": calls}
    return results


def geometry_change(stock, programs, root, retain):
    sizes = [(5, 3), (3, 5), (5, 3)]
    pattern, pixels = root / "resize-%02d.png", []
    for i, (w, h) in enumerate(sizes, start=1):
        image, fmt, rgb, _ = png(w, h, 2, 8, 0, 0, 3 * i)
        assert fmt == "rgb24"
        (root / f"resize-{i:02d}.png").write_bytes(image)
        pixels.append(rgb)
    info = probe(stock, pattern, "frame=width,height,pix_fmt", "-threads", "1")["frames"]
    assert [(f["width"], f["height"], f["pix_fmt"]) for f in info] == [(w, h, "rgb24") for w, h in sizes]
    w, h = sizes[0]
    results = {}
    for flip in (False, True):
        name = "flipped" if flip else "plain"
        stock_wire = output(argv(stock / "ffmpeg", pattern, stock=True, flip=flip))
        raw = output([stock / "ffmpeg", "-v", "error", "-xerror", "-threads", "1", "-filter_threads", "1", "-i", pattern,
                      *(["-vf", "hflip"] if flip else []), "-map", "0:v:0", "-fps_mode", "passthrough", "-pix_fmt", "rgb24",
                      "-threads", "1", "-f", "rawvideo", "pipe:1"])
        step = 3 * w * h
        assert len(raw) == step * len(sizes)
        decoded = [raw[i:i + step] for i in range(0, len(raw), step)]
        stock_packets = packets_for(stock_wire, decoded, w, h, "stock implicit scale " + name)
        for i in (0, 2):
            compare_bytes("unchanged geometry", decoded[i], reflected(pixels[i], "rgb24", w, h) if flip else pixels[i])
        if retain:
            archive_stream(retain, f"geometry-{name}-stock", stock_wire)
        for mode, exe in programs.items():
            first = output(argv(exe, pattern, limit=1, flip=flip))
            r = run(argv(exe, pattern, flip=flip), env=test_env(hooked=mode == "diagnostic"))
            assert r.returncode == 1, (name, mode, r.stderr)
            compare_bytes(name + " exact completed packet", r.stdout, first)
            packets_for(r.stdout, decoded[:1], w, h, "checked geometry prefix " + name)
            if mode == "diagnostic":
                calls = qoi_trace(r.stderr, w, h, flip=flip)
                assert calls["encoder_calls"] == 1 and calls["receive_ok"] == 2, calls
            if retain and mode == "public":
                archive_stream(retain, f"geometry-{name}-public-prefix", r.stdout)
        results[name] = {"input_extents": sizes, "stock_output_extents": [sizes[0]] * len(stock_packets),
                         "stock_scaled_frames": len(stock_packets), "stock_packet_sizes": [len(p.data) for p in stock_packets],
                         "checked_status": r.returncode, "checked_output_extents": [sizes[0]], "checked_prefix_bytes": len(first),
                         "first_packet_same_encoded_bytes": first == stock_packets[0].data, "trace": calls}
    return results


def live_pipe(stock, programs, media, cases, full):
    source, w, h, frames = media["qtrle"]
    movie = source.read_bytes()
    split = len(movie) - 4096
    report = {}
    for mode, exe in (("stock", stock / "ffmpeg"), *programs.items()):
        count = (cases["qtrle_plain_file"]["stock_packet_sizes"][0] if mode == "stock" else
                 len(full["qtrle", False][0].data))
        with subprocess.Popen(argv(exe, "-", stock=mode == "stock"), stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE, env=test_env()) as child:
            try:
                child.stdin.write(movie[:split])
                child.stdin.flush()
                first = read_before_eof(child.stdout.fileno(), count)
                packets_for(first, frames[:1], w, h, mode + " before EOF")
                tail, err = child.communicate(movie[split:], timeout=30)
                assert child.returncode == 0, (mode, err)
                packets_for(first + tail, frames, w, h, mode + " live")
            finally:
                if child.poll() is None:
                    child.kill()
                    child.communicate()
        report[mode] = {"first_packet_before_eof": count, "input_bytes_withheld": len(movie) - split, "frames": len(frames)}
    return report


def named_outputs(stock, programs, media, root):
    source, w, h, frames = media["bottom_up"]
    results = {}
    for mode, exe in (("stock", stock / "ffmpeg"), *programs.items()):
        env = test_env(hooked=mode == "diagnostic")
        dest = root / f"existing-{mode}.qoi"
        original = b"keep the previous file" * 100
        dest.write_bytes(original)
        r = run(argv(exe, source, dest=dest, stock=mode == "stock", limit=1), env=env)
        assert dest.read_bytes() == original and not r.stdout, (mode, r.stderr)
        assert (b"already exists" in r.stderr) if mode == "stock" else r.returncode > 0, (mode, r.stderr)
        preserved_status = r.returncode
        r = run(argv(exe, source, dest=dest, stock=mode == "stock", limit=1, overwrite=True), env=env)
        assert r.returncode == 0 and not r.stdout, (mode, r.stderr)
        packets_for(dest.read_bytes(), frames[:1], w, h, mode + " overwrite")
        results[mode] = {"existing_file_preserved_without_y": True, "without_y_status": preserved_status,
                         "replacement_bytes": dest.stat().st_size}
    for mode, exe in programs.items():
        # Isolate the file being protected so an alias regression cannot damage the other fixtures.
        copy, alias = root / f"input-{mode}.mov", root / f"alias-{mode}.mov"
        original = source.read_bytes()
        copy.write_bytes(original)
        os.link(copy, alias)
        r = run(argv(exe, copy, dest=alias, overwrite=True), env=test_env(hooked=mode == "diagnostic"))
        assert r.returncode > 0 and alias.read_bytes() == original, (mode, r.stderr)
        results[mode]["same_inode_preserved_with_y"] = True
    return results


def rejected(stock, programs, media, root, full):
    source, w, h, frames = media["qtrle"]
    cases = {}
    for label, path, expected, stock_accept in (
            ("truncated_video", root / "truncated-packet.mov", frames[:5], False),
            ("truncated_header", root / "truncated-header.mov", [], False),
            ("audio_only", root / "stereo.wav", [], False), ("empty", root / "empty", [], False),
            ("native_argb", root / "alpha.mov", [], True), ("reordered_native_yuv", root / "reordered.mp4", [], True)):
        ref = run(argv(stock / "ffmpeg", path, stock=True, flip=True))
        assert (ref.returncode == 0) == stock_accept, (label, ref.stderr)
        wanted = [reflected(f, "rgb24", w, h) for f in expected]
        if not stock_accept:
            packets_for(ref.stdout, wanted, w, h, label + " stock")
        else:
            # Stock can insert pixel conversion. Compare its converted QOI pixels to its own RGB output.
            sw, sh = (35, 23) if label == "reordered_native_yuv" else (w, h)
            raw = output([stock / "ffmpeg", "-v", "error", "-threads", "1", "-i", path, "-vf", "hflip",
                          "-map", "0:v:0", "-fps_mode", "passthrough", "-pix_fmt", "rgb24", "-threads", "1",
                          "-f", "rawvideo", "pipe:1"])
            step = sw * sh * 3
            stock_frames = [raw[i:i + step] for i in range(0, len(raw), step)]
            packets_for(ref.stdout, stock_frames, sw, sh, label + " stock conversion")
        for mode, exe in programs.items():
            r = run(argv(exe, path, flip=True), env=test_env(hooked=mode == "diagnostic"))
            assert r.returncode > 0, (label, mode, r.stderr)
            packets_for(r.stdout, wanted, w, h, label + " checked")
            if mode == "diagnostic":
                calls = qoi_trace(r.stderr, w, h, flip=True)
        cases[label] = {"stock_status": ref.returncode, "stock_packets": len(stock_frames) if stock_accept else len(expected),
                        "checked_status": r.returncode, "checked_packets": len(expected), "trace": calls}
    for mode, exe in programs.items():
        r = run(argv(exe, source, layout="yuv420p"), env=test_env(hooked=mode == "diagnostic"))
        assert r.returncode > 0 and not r.stdout, (mode, r.stderr)
    cases["requested_yuv"] = {"checked_status": r.returncode, "checked_packets": 0}
    for site in ("qoi_encode:2", "write:2", "hflip_row:25"):
        r = run(argv(programs["diagnostic"], source, flip=True), env=test_env(hooked=True, fail=site))
        assert r.returncode == 1, (site, r.stderr)
        compare_bytes(site + " packet prefix", r.stdout, full["qtrle", True][0].data)
        calls = qoi_trace(r.stderr, w, h, flip=True, fail=site)
        if site == "qoi_encode:2":
            assert calls["encoder_calls"] == 2 and calls["encoder_refusals"] == 1
        cases[site] = {"checked_packets": 1, "trace": calls}
    return cases


def sink_failures(programs, media, root, full):
    source, w, h, frames = media["qtrle"]
    prefix = b"".join(p.data for p in full["qtrle", False][:2])
    results = {}
    for mode, exe in programs.items():
        env = test_env(hooked=mode == "diagnostic")
        # The kernel accepts exactly two complete packets, then returns EFBIG on the third write.
        def file_limit():
            signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
            resource.setrlimit(resource.RLIMIT_FSIZE, (len(prefix), len(prefix)))

        dest = root / f"limited-{mode}.qoi"
        r = subprocess.run(argv(exe, source, dest=dest), capture_output=True, env=env, preexec_fn=file_limit, timeout=30)
        assert r.returncode == 1 and not r.stdout, (mode, r.returncode, r.stderr)
        compare_bytes(mode + " physical EFBIG prefix", dest.read_bytes(), prefix)
        packets_for(dest.read_bytes(), frames[:2], w, h, mode + " limited sink")
        if mode == "diagnostic":
            calls = qoi_trace(r.stderr, w, h)
            assert len(calls["encoded_packet_sizes"]) == 3 and calls["stdio_bytes"] == len(prefix), calls
            results["regular_file_limit"] = {"accepted_bytes": len(prefix), "complete_packets": 2, "trace": calls}
        reader, writer = os.pipe()
        os.close(reader)
        try:
            r = run(argv(exe, source, limit=1), stdout=writer, env=env)
        finally:
            os.close(writer)
        assert r.returncode == 1, (mode, r.returncode, r.stderr)
        if mode == "diagnostic":
            calls = qoi_trace(r.stderr, w, h)
            assert len(calls["encoded_packet_sizes"]) == 1 and not calls.get("stdio_bytes"), calls
            results["closed_pipe"] = {"complete_packets": 0, "trace": calls}
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffmpeg-build", type=Path, default=STOCK.parent / "vive")
    parser.add_argument("--stock-build", type=Path, default=STOCK)
    parser.add_argument("--public", type=Path)
    parser.add_argument("--diagnostic", type=Path)
    parser.add_argument("--source-revision", help="Git revision used for the client binaries")
    parser.add_argument("--sanitize", action="store_true", help="build or require ASan/UBSan on the checked clients")
    parser.add_argument("--retain-streams", type=Path, help="save both encoders' full, gzip-compressed output streams")
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    stock = args.stock_build.resolve()
    banner = verify_reference(stock / "ffmpeg")
    assert "--enable-libvive-" not in "\n".join(banner)
    with TemporaryDirectory(prefix="vive-qoi-pipeline-") as directory:
        root = Path(directory)
        programs = {"public": args.public or build_program(root / "public", args.ffmpeg_build, False, args.sanitize),
                    "diagnostic": args.diagnostic or build_program(root / "diagnostic", args.ffmpeg_build, True, args.sanitize)}
        if args.sanitize:
            for executable in programs.values():
                symbols = output(["nm", "-u", executable])
                assert b"asan_init" in symbols and b"ubsan_handle_" in symbols, executable
        media, meta = fixtures(stock, root)
        cases, full = positives(stock, programs, media, root, args.retain_streams)
        transfer = transfer_cases(stock, programs, media, root)
        changes = mixed_transfers(stock, programs, root, args.retain_streams)
        geometry = geometry_change(stock, programs, root, args.retain_streams)
        live = live_pipe(stock, programs, media, cases, full)
        files = named_outputs(stock, programs, media, root)
        refusals = rejected(stock, programs, media, root, full)
        sinks = sink_failures(programs, media, root, full)
    report = {"client_revision": args.source_revision, "ffmpeg_revision": REVISION, "stock_version": banner[0],
              "system": platform.system(), "architecture": platform.machine(),
              "sanitizers_on_client": ["address", "undefined"] if args.sanitize else [],
              "qtrle_packet_kinds": meta["qtrle"]["packet_kinds"],
              "unsupported_native_reordered_stream": meta["mpeg4"],
              "comparisons": cases, "transfer": transfer, "mixed_transfers": changes, "geometry_change": geometry,
              "live_pipe": live, "files": files,
              "rejections": refusals, "sink_failures": sinks}
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(cases)} packet/pixel comparisons, {len(transfer)} static and {len(changes)} mixed transfers, "
          f"{len(geometry)} geometry refusals, live pipe, overwrites, "
          f"{len(refusals)} rejection cases, {len(sinks)} OS sink failures")


if __name__ == "__main__":
    main()
