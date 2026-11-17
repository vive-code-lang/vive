"""Compare frame assembly, state and fragmented public parser output with pinned stock FFmpeg."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from h264_mc_chroma import fixtures
from upstream.avclient import client_link


def client(build, output):
    args = client_link(build)
    args[args.index("-o") + 1] = output
    wrap = ["-DWRAP_ALLOCATOR", "-Wl,--wrap=av_fast_realloc"] if sys.platform.startswith("linux") else []
    subprocess.run([args[0], "-I.", "-Isrc", *wrap, HERE / "check.c", *args[1:]], cwd=build, check=True)
    return output


def check(stock, vive, work, samples=None):
    work.mkdir(parents=True, exist_ok=True)
    clients = (client(stock, work / "stock"), client(vive, work / "vive"))
    h264 = work / "phases.h264"
    h264.write_bytes(fixtures.stream(8, 1, 3))
    dnxhd = work / "clip.dnxhd"
    # Two distinct DNxHR frames exercise a boundary found in the next input chunk.
    frame = bytes((i * 5 + i // 251) & 255 for i in range(256 * 144 * 2))
    subprocess.run([stock / "ffmpeg", "-nostdin", "-v", "error", "-y", "-f", "rawvideo", "-pixel_format",
                    "yuv422p", "-video_size", "256x144", "-i", "pipe:0", "-threads:v", "1", "-c:v",
                    "dnxhd", "-profile:v", "dnxhr_lb", "-f", "dnxhd", dnxhd],
                   input=frame + frame[::-1], check=True)
    mpeg = work / "reordered.m2v"
    frames = bytes((i * 17 + i // 89) & 255 for i in range(64 * 48 * 3 // 2 * 10))
    subprocess.run([stock / "ffmpeg", "-nostdin", "-v", "error", "-y", "-f", "rawvideo", "-pixel_format",
                    "yuv420p", "-video_size", "64x48", "-i", "pipe:0", "-threads:v", "1", "-c:v",
                    "mpeg2video", "-bf", "2", "-g", "6", "-f", "mpeg2video", mpeg], input=frames, check=True)
    cases = [()]
    for codec, path in (("h264", h264), ("dnxhd", dnxhd), ("mpeg2video", mpeg)):
        cases.extend((codec, path, str(size)) for size in (1, 7, 257, 4093, path.stat().st_size))
    if samples:
        for codec, relative in (("aac", "aac/foo.aac"), ("ac3", "ac3/millers_crossing_4.0.ac3"),
                                ("flac", "filter/out-of-phase-1000hz.flac"),
                                ("hevc", "hevc/atc-sei-reset.hevc"),
                                ("mpeg4", "mpeg4/mpeg4_sstp_dpcm.m4v")):
            path = samples / relative
            cases.extend((codec, path, str(n)) for n in (1, 17, 4093, path.stat().st_size))
    for args in cases:
        original, checked = (subprocess.check_output([p, *args]) for p in clients)
        if checked != original:
            raise ValueError(f"parser output or state differs at {args}")
    print(f"Matched frame-boundary and timestamp histories and {len(cases)-1} fragmented parser streams.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        parser.add_argument("--" + name, required=True, type=Path)
    parser.add_argument("--samples", type=Path, help="additional fragmented audio and video from FFmpeg FATE")
    args = parser.parse_args()
    check(args.stock.resolve(), args.vive.resolve(), args.work.resolve(), args.samples)
