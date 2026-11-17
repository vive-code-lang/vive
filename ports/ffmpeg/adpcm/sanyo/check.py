"""Compare public Sanyo libavcodec packet transcripts between two FFmpeg builds."""
import argparse
from pathlib import Path
import subprocess
import sys
import zlib

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def run(build, source, dest):
    cmd = client_link(build)
    cmd[cmd.index("ffprobe_g")] = str(dest)
    cmd[1:1] = ["-I", str(build), "-I", str(source), str(HERE / "packets.c")]
    subprocess.run(cmd, cwd=build, check=True)
    return subprocess.check_output([dest])


def recording(ffmpeg, source, samples, width):
    name = f"adpcm-sanyo-{width}bit"
    wave = samples / f"sanyo-mono-{width}bit-8000.wav"
    argv = [ffmpeg, "-nostdin", "-v", "error", "-i", wave, "-af", "aresample",
            "-bitexact", "-f", "s16le", "pipe:1"]
    pcm = subprocess.check_output(argv)
    table = (source / "tests/ref/fate" / name).read_text()
    at = 0
    for row in table.splitlines():
        if row.startswith("#"):
            continue
        size, checksum = row.split(",")[-2:]
        size = int(size)
        frame = pcm[at:at + size]
        if len(frame) != size or zlib.adler32(frame, 0) != int(checksum, 16):
            raise ValueError(f"{name} FATE checksum mismatch at PCM byte {at}")
        at += size
    if at != len(pcm):
        raise ValueError(f"{name} has {len(pcm) - at} trailing PCM bytes")
    return len(pcm)


def compare(builds, out, samples=None):
    out.mkdir(parents=True, exist_ok=True)
    reference = None
    for arm in ("stock", "vive"):
        transcript = run(builds / arm, builds / ("src-" + arm), out / arm)
        (out / (arm + ".bin")).write_bytes(transcript)
        if reference is not None and transcript != reference:
            raise ValueError("Sanyo packet decoder transcripts differ")
        reference = transcript
        if samples:
            for width in (3, 4, 5):
                size = recording(builds / arm / "ffmpeg", builds / ("src-" + arm), samples, width)
                print(f"{arm} Sanyo {width}-bit FATE reference matched {size} PCM bytes")
    return len(reference)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--samples", type=Path, help="directory containing the FATE Sanyo recordings")
    args = parser.parse_args()
    print(f"Matched {compare(args.build.resolve(), args.out.resolve(), args.samples)} transcript bytes")
