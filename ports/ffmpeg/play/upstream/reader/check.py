"""Compare the real stock and checked FFplay readers on multiplexed input."""
import argparse
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import zlib


def fixture(encoder, directory):
    width, height, count = 32, 24, 12
    frames = bytes(16 + (i * 13 + frame * 5) % 209 for frame in range(count)
                   for i in range(width * height * 3 // 2))
    video = directory / "frames.yuv"
    video.write_bytes(frames)
    args = ["-f", "rawvideo", "-pixel_format", "yuv420p", "-video_size", f"{width}x{height}",
            "-framerate", "12", "-i", video]
    for channel, increment in enumerate((193, 317)):
        audio = directory / f"audio{channel}.s16"
        audio.write_bytes(b"".join(struct.pack("<h", (i * increment) % 56001 - 28000) for i in range(8000)))
        args += ["-f", "s16le", "-ar", "8000", "-ac", "1", "-i", audio]
    captions = directory / "captions.srt"
    captions.write_text("1\n00:00:00,100 --> 00:00:00,650\nreader sees this\n\n")
    result = directory / "streams.mkv"
    subprocess.run([encoder, "-v", "error", "-y", *args, "-f", "srt", "-i", captions,
                    "-map", "0:v", "-map", "1:a", "-map", "2:a", "-map", "3:s", "-c", "copy",
                    "-metadata:s:a:0", "language=eng", "-metadata:s:a:1", "language=spa",
                    "-metadata:s:s:0", "language=eng", "-allow_raw_vfw", "1", result], check=True)
    return result


def cover_art(encoder, directory):
    """Embed a PNG in a FLAC PICTURE block. No external image utility is needed."""
    audio = directory / "plain.flac"
    subprocess.run([encoder, "-v", "error", "-y", "-f", "s16le", "-ar", "8000", "-ac", "1",
                    "-i", directory / "audio0.s16", "-c:a", "flac", audio], check=True)
    def chunk(tag, data):
        return struct.pack(">I", len(data)) + tag + data + struct.pack(">I", zlib.crc32(tag + data))
    png = (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", 8, 8, 8, 2, 0, 0, 0)) +
           chunk(b"IDAT", zlib.compress((b"\0" + b"\x90\x40\x70" * 8) * 8)) + chunk(b"IEND", b""))
    mime = b"image/png"
    picture = struct.pack(">II", 3, len(mime)) + mime + struct.pack(">IIIIII", 0, 8, 8, 24, 0, len(png)) + png
    original = audio.read_bytes()
    end = 8 + int.from_bytes(original[5:8], "big")
    head = original[:4] + bytes([original[4] & 127]) + original[5:end]
    result = directory / "cover.flac"
    result.write_bytes(head + bytes([6 | (original[4] & 128)]) + len(picture).to_bytes(3, "big") +
                       picture + original[end:])
    return result


def pressure_fixture(directory):
    # Thirty-two frames exceed FFplay's aggregate queue budget before their
    # half second of playback completes.
    result = directory / "pressure.y4m"
    with result.open("wb") as f:
        f.write(b"YUV4MPEG2 W800 H600 F64:1 Ip A1:1 C420jpeg\n")
        for i in range(32):
            f.write(b"FRAME\n" + bytes([32+i]) * (800*600) + bytes([128]) * (800*600//2))
    return result


def play(exe, media, options, env, *, pipe, trace):
    command = [exe, "-hide_banner", "-nostats", "-autoexit", "-noframedrop",
               "-af", "ashowinfo", "-vf", "showinfo", *options, "-" if pipe else media]
    trace.unlink(missing_ok=True)
    pressure = trace.with_suffix(".pressure")
    pressure.unlink(missing_ok=True)
    result = subprocess.run(command, env=env | {"VIVE_FFPLAY_PACKETS": str(trace),
                            "VIVE_FFPLAY_PRESSURE": str(pressure)}, capture_output=True,
                            input=media.read_bytes() if pipe else None, timeout=12)
    trace.with_suffix(".stderr").write_bytes(result.stderr)
    # ashowinfo writes a complete sample record in one call to av_log. showinfo
    # writes the frame header and its checksum separately. The decoder threads
    # can interleave those calls, even within a single stderr line.
    record = rb"n:\s*\d+ pts:\s*(NOPTS|-?\d+) pts_time:\S+"
    samples = re.findall(record + rb" fmt:\S+ channels:\d+ chlayout:[^\n]*? rate:\d+ nb_samples:\d+ checksum:([0-9A-Fa-f]+)", result.stderr)
    frame_pts = re.findall(record + rb"\s+duration:", result.stderr)
    frame_checksums = re.findall(rb"checksum:([0-9A-Fa-f]+) plane_checksum:", result.stderr)
    def frames(pairs):
        return [(None if pts == b"NOPTS" else int(pts), checksum.decode()) for pts, checksum in pairs]
    outputs = {"audio": frames(samples), "video": frames(zip(frame_pts, frame_checksums, strict=True))}
    outputs["exit"] = result.returncode
    outputs["unmatched"] = b"does not match any" in result.stderr
    if trace.exists(): outputs["packets"] = trace.read_text().splitlines()
    if pressure.exists(): outputs["queue_full"] = True
    return outputs


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "encoder", "sdl-prefix", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    p.add_argument("--trace-packets", action="store_true",
                   help="relink each configured ffplay with the same queue observer")
    p.add_argument("--cover", action="store_true", help="exercise attached pictures using a FLAC encoder and PNG decoder")
    p.add_argument("--events", action="store_true", help="observe SDL pause/resume and bidirectional queue seeks")
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    args.out = args.out.resolve()
    if args.trace_packets or args.events:
        sys.path.insert(0, str(Path(__file__).resolve().parents[3]))
        from play.upstream.reader.reader_observer import traced_player
        args.stock, args.vive = [traced_player(exe, args.out / name) for name, exe in
                                 (("stock-observer", args.stock), ("vive-observer", args.vive))]
    media = fixture(args.encoder, args.out)
    truncated = args.out / "truncated.mkv"
    wire = media.read_bytes()
    truncated.write_bytes(wire[:len(wire) * 2 // 3])
    env = os.environ | {"SDL_VIDEODRIVER": "dummy", "SDL_AUDIODRIVER": "dummy", "SDL_RENDER_DRIVER": "software"}
    for key in ("DYLD_LIBRARY_PATH", "LD_LIBRARY_PATH"):
        env[key] = str(args.sdl_prefix.resolve() / "lib") + os.pathsep + env.get(key, "")
    cases = [
        ("default", media, [], False),
        ("stdin", media, [], True),
        ("spanish-audio", media, ["-ast", "a:m:language:spa", "-sst", "s:0"], False),
        ("only-second-audio", media, ["-nodisp", "-ast", "a:1", "-sn"], False),
        ("video-only", media, ["-an", "-sn"], False),
        ("no-subtitles", media, ["-sn"], False),
        ("range", media, ["-t", "0.25"], False),
        ("seek-range", media, ["-ss", "0.25", "-t", "0.25"], False),
        ("finite-loop", media, ["-loop", "2"], False),
        ("unmatched", media, ["-nodisp", "-ast", "a:99"], False),
        ("truncated-pipe", truncated, [], True),
    ]
    if args.cover:
        cover = cover_art(args.encoder, args.out)
        cases.append(("attached-picture", cover, [], False))
    if args.trace_packets:
        cases.append(("queue-pressure", pressure_fixture(args.out), ["-an"], False))
    rows = {}
    for label, stream, options, pipe in cases:
        observed = [play(exe, stream, options, env, pipe=pipe, trace=args.out / f"{label}-{arm}.packets")
                    for arm, exe in (("stock", args.stock), ("vive", args.vive))]
        if observed[0] != observed[1]:
            raise ValueError(f"{label} differed: {observed}")
        rows[label] = observed[1]
    assert len(rows["default"]["video"]) == 12 and rows["default"]["audio"]
    assert rows["spanish-audio"]["audio"] != rows["default"]["audio"]
    assert len(rows["range"]["video"]) == 4
    assert len(rows["finite-loop"]["video"]) == 2 * len(rows["default"]["video"])
    assert rows["unmatched"]["unmatched"] and not rows["unmatched"]["audio"]
    if args.trace_packets:
        default = rows["default"]["packets"]
        for track in "vas":
            assert any(row.startswith(track + " ") and int(row.split()[5]) for row in default)
            assert any(row.startswith(track + " ") and not int(row.split()[5]) for row in default)
        assert not any(row.startswith("s ") for row in rows["no-subtitles"]["packets"])
        assert rows["queue-pressure"].get("queue_full") and len(rows["queue-pressure"]["video"]) == 32
        failures = [("io-failure", media, "VIVE_FFPLAY_IO_FAILURE")]
        if args.cover:
            pictures = [row for row in rows["attached-picture"]["packets"] if row.startswith("v ")]
            assert sum(int(row.split()[5]) > 0 for row in pictures) == 1
            failures.append(("cover-ref-failure", cover, "VIVE_FFPLAY_COVER_FAILURE"))
        for label, stream, key in failures:
            observed = [play(exe, stream, [], env | {key: "1"}, pipe=False, trace=args.out / f"{label}-{arm}.packets")
                        for arm, exe in (("stock", args.stock), ("vive", args.vive))]
            # FF_QUIT_EVENT can win the race against either decoder. The
            # demux thread's ordered packet handoff and clean process exit
            # remain deterministic.
            left, right = observed
            assert left["exit"] == right["exit"] == 0 and left.get("packets", []) == right.get("packets", [])
            rows[label] = dict(exit=right["exit"], packets=right.get("packets", []))
    if args.events:
        from play.upstream.reader.events import controls
        rows["interactive"] = controls({"stock": args.stock, "vive": args.vive}, args.sdl_prefix.resolve(), args.out)
    (args.out / "qualification.json").write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} real FFplay selections, seeks, ranges, file/pipe and EOF cases matched")


if __name__ == "__main__":
    main()
