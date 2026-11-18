"""Compare complete 2:1 USAC SBR decodes from independent exhale recordings.

Run encode with exhale 1.2.2, the FFmpeg FATE sample directory and a scratch
directory. Run check against the original and checked FFmpeg builds using
that directory. The encoder is only needed to create the fixtures.
"""
import argparse
import json
from array import array
from pathlib import Path
import shlex
import subprocess
import tempfile
import wave


PRESETS = (("mono-a", "a", 1), ("stereo-b", "b", 2), ("stereo-e", "e", 2))


def encode(encoder, samples, directory):
    directory.mkdir(parents=True, exist_ok=True)
    source = samples / "aac/al_sbr_hq_cm_48_2.s16"
    with source.open("rb") as pcm:
        data = array("h")
        data.frombytes(pcm.read(4 * 48000 * 2 * 2))
    with tempfile.TemporaryDirectory(dir=directory) as staging:
        tmp = Path(staging)
        for channels in (1, 2):
            with wave.open(str(tmp / f"input-{channels}.wav"), "wb") as stream:
                stream.setparams((channels, 2, 48000, 0, "NONE", "not compressed"))
                stream.writeframes((data[::2] if channels == 1 else data).tobytes())
        for name, preset, channels in PRESETS:
            wav = tmp / f"input-{channels}.wav"
            output = tmp / f"usac-sbr-{name}.m4a"
            subprocess.run([encoder, preset, wav, output], check=True, stdout=subprocess.DEVNULL)
        for name, _, _ in PRESETS:
            clip = f"usac-sbr-{name}.m4a"
            (tmp / clip).replace(directory / clip)


def usac_frame_index(config):
    bits = "".join(f"{b:08b}" for b in config)
    pos = 0

    def read(count):
        nonlocal pos
        part = bits[pos:pos + count]
        if len(part) != count:
            raise ValueError("truncated AudioSpecificConfig")
        pos += count
        return int(part, 2)

    obj = read(5)
    if obj == 31:
        obj = 32 + read(6)
    if obj != 42:
        raise ValueError(f"expected a USAC stream, found audio object type {obj}")
    if read(4) == 15:
        read(24)
    read(4)  # channelConfiguration
    if read(5) == 31:
        read(24)
    return read(3)


def check(stock, checked, directory, execute):
    total = 0
    for name, _, channels in PRESETS:
        clip = directory / f"usac-sbr-{name}.m4a"
        raw = subprocess.check_output([*execute, stock / "ffprobe", "-v", "error", "-show_data",
                                       "-show_entries", "stream=extradata,sample_rate,channels", "-of", "json", clip])
        stream, = json.loads(raw)["streams"]
        config = bytes.fromhex(" ".join(row.split(": ", 1)[1].split("  ", 1)[0]
                                        for row in stream["extradata"].splitlines() if row))
        if usac_frame_index(config) != 3 or int(stream["sample_rate"]) != 48000 or stream["channels"] != channels:
            raise ValueError(f"{clip.name} did not carry the expected 2:1 USAC SBR configuration")
        for cpu in (["-cpuflags", "0"], []):
            args = ["-nostdin", "-v", "error", "-xerror", *cpu, "-threads", "1", "-c:a", "aac", "-i", clip,
                    "-map", "0:a:0", "-c:a", "pcm_f32le", "-f", "f32le", "pipe:1"]
            a, b = [subprocess.check_output([*execute, product / "ffmpeg", *args]) for product in (stock, checked)]
            if not a or a != b:
                raise ValueError(f"{clip.name}, {'portable' if cpu else 'detected'} CPU: float32 PCM differs")
            total += len(a) // 4
    print(f"three 2:1 USAC SBR streams, {total} exact float32 samples across portable and detected CPU settings")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    operations = p.add_subparsers(dest="action", required=True)
    prep = operations.add_parser("encode", help="create reusable compressed fixtures with exhale 1.2.2")
    for field in ("encoder", "samples", "directory"):
        prep.add_argument(field, type=Path)
    verify = operations.add_parser("check", help="decode and compare the generated fixtures")
    for field in ("stock", "checked", "directory"):
        verify.add_argument(field, type=Path)
    verify.add_argument("--target-exec", default="", help="optional target execution prefix")
    args = p.parse_args()
    if args.action == "encode":
        encode(args.encoder, args.samples, args.directory)
    else:
        check(args.stock, args.checked, args.directory, shlex.split(args.target_exec))
