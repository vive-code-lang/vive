"""Compare the HEVC dovi_rpu filter's public output against the pinned FFmpeg build."""
import argparse
import json
from pathlib import Path
import re
import subprocess


STREAMS = ("hevc/dv84.mov", "mov/dovi-p5.mp4", "mov/dovi-p81.mp4",
           "mov/dovi-p7-hvce.mp4", "mov/dovi-p7.mp4")


def filter_video(build, stream, mode):
    result = subprocess.run([build / "ffmpeg", "-v", "error", "-nostdin", "-i", stream,
                             "-map", "0:v:0", "-c", "copy", "-bsf:v",
                             f"hevc_mp4toannexb,dovi_rpu=compression={mode}",
                             "-f", "hevc", "pipe:1"], capture_output=True)
    diagnostics = re.sub(rb" @ 0x[0-9a-fA-F]+", b" @ <context>", result.stderr)
    return result.returncode, result.stdout, diagnostics


def decoded(build, stream=None, packet=None):
    source = ["-i", stream] if stream else ["-f", "hevc", "-i", "pipe:0"]
    frames = subprocess.run([build / "ffprobe", "-v", "error", *source,
                             "-select_streams", "v:0", "-show_frames", "-show_entries",
                             "frame=side_data_list", "-of", "json"], input=packet,
                            capture_output=True, check=True)
    metadata = [[item for item in frame.get("side_data_list", ())
                 if item["side_data_type"] == "Dolby Vision Metadata"]
                for frame in json.loads(frames.stdout)["frames"]]
    pixels = subprocess.run([build / "ffmpeg", "-v", "error", "-noautorotate", *source, "-map", "0:v:0",
                             "-fps_mode", "passthrough", "-c:v", "rawvideo",
                             "-f", "framemd5", "pipe:1"], input=packet,
                            capture_output=True, check=True)
    checksums = [line.split(b",")[4:6] for line in pixels.stdout.splitlines()
                 if line and not line.startswith(b"#")]
    return metadata, checksums


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("samples", type=Path)
    args = parser.parse_args()
    accepted = rejected = size = frames = 0
    for path in STREAMS:
        original = decoded(args.stock, stream=args.samples / path)
        for mode in ("none", "limited", "extended"):
            stock = filter_video(args.stock, args.samples / path, mode)
            candidate = filter_video(args.candidate, args.samples / path, mode)
            if stock != candidate:
                raise SystemExit(f"{path} {mode}: packet bytes, status or diagnostics differ")
            if stock[0]:
                rejected += 1
            else:
                regenerated = decoded(args.candidate, packet=candidate[1])
                if original != regenerated:
                    raise SystemExit(f"{path} {mode}: decoded pictures or Dolby display metadata differ")
                frames += len(regenerated[0])
                accepted += 1
                size += len(stock[1])
    print(f"{accepted} HEVC streams regenerated ({size:,} bytes, {frames} frames), {rejected} matched refusals")


if __name__ == "__main__":
    main()
