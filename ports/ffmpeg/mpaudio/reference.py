"""Create deterministic Layer III packets with installed LAME and fetch pinned FFmpeg FATE inputs."""
import argparse
import ctypes as C
import math
from pathlib import Path
import random
import subprocess

FATE = ("compl", "he_32khz", "he_44khz", "he_48khz", "hecommon", "si", "si_block")
MINIMP3_REV = "ea99364f61c14656440e8d77e9c233ccf3124633"
MINIMP3 = ("l3-he_mode.bit", "l3-test45.bit", "l3-test46.bit")
CASES = [
    ("mpeg1-joint-crc", 44100, 2, 128, 1, True, False, False),
    ("mpeg1-stereo-vbr", 48000, 2, 160, 0, False, True, False),
    ("mpeg1-mono", 32000, 1, 80, 3, False, False, False),
    ("mpeg2-joint", 22050, 2, 64, 1, False, False, False),
    ("mpeg2-mono-crc", 24000, 1, 48, 3, True, False, True),
    ("mpeg25-joint-crc", 11025, 2, 48, 1, True, False, False),
    ("mpeg25-mono", 8000, 1, 32, 3, False, False, False),
]


def fate_samples(directory):
    files = [f"mp3-conformance/{name}.{ext}" for name in FATE for ext in ("bit", "f32")]
    files += ["mpegaudio/extra_overread.mp3", "mpegaudio/extra_overread.f32"]
    for name in files:
        target = directory / name
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.exists():
            subprocess.run(["curl", "-fsSL", "https://fate-suite.ffmpeg.org/" + name, "-o", target], check=True)


def minimp3_samples(directory):
    target=directory/"minimp3"
    target.mkdir(parents=True,exist_ok=True)
    for name in MINIMP3:
        path=target/name
        if not path.exists():
            url=f"https://raw.githubusercontent.com/lieff/minimp3/{MINIMP3_REV}/vectors/{name}"
            subprocess.run(["curl","-fsSL",url,"-o",path],check=True)


def lame_library(path):
    lib = C.CDLL(str(path))
    word, ptr = C.c_int, C.c_void_p
    for name, args, result in [("lame_init", [], ptr), ("get_lame_version", [], C.c_char_p),
                               ("lame_init_params", [ptr], word), ("lame_close", [ptr], word),
                               ("lame_encode_buffer_interleaved", [ptr, ptr, word, ptr, word], word),
                               ("lame_encode_buffer", [ptr, ptr, ptr, word, ptr, word], word),
                               ("lame_encode_flush", [ptr, ptr, word], word),
                               ("lame_get_lametag_frame", [ptr, ptr, C.c_size_t], C.c_size_t)]:
        fn = getattr(lib, name)
        fn.argtypes, fn.restype = args, result
    for key in ("num_channels", "in_samplerate", "out_samplerate", "mode", "brate", "VBR", "VBR_q",
                "bWriteVbrTag", "disable_reservoir", "error_protection", "quality"):
        getattr(lib, "lame_set_" + key).argtypes = [ptr, word]
    return lib


def audio(rate, channels):
    # Tonal passages, independent channels, near silence and abrupt attacks
    # exercise actual encoder decisions without editing compressed bytes.
    rng = random.Random(8191 + rate)
    count = rate + 217
    samples = (C.c_int16 * (channels * count))()
    for i in range(count):
        for ch in range(channels):
            phase = i / rate
            tonal = 13000*math.sin(2*math.pi*(257+41*ch)*phase) + 3500*math.sin(2*math.pi*1507*phase)
            within = i % (rate//6)
            x = rng.randint(-29000, 29000) if within < rate//450 else tonal if within < rate//9 else 0
            samples[channels*i+ch] = round(x)
    return count, samples


def encode(lib, row, directory):
    name, rate, channels, bitrate, mode, crc, vbr, no_reservoir = row
    count, samples = audio(rate, channels)
    ctx = lib.lame_init()
    assert ctx
    try:
        for key, value in (("num_channels", channels), ("in_samplerate", rate), ("out_samplerate", rate),
                           ("mode", mode), ("brate", bitrate), ("VBR", 4 if vbr else 0), ("VBR_q", 4),
                           ("bWriteVbrTag", 1), ("disable_reservoir", no_reservoir),
                           ("error_protection", crc), ("quality", 2)):
            assert getattr(lib, "lame_set_" + key)(ctx, value) == 0
        assert lib.lame_init_params(ctx) == 0
        buf = C.create_string_buffer(2*count + 7200)
        n = (lib.lame_encode_buffer_interleaved(ctx, samples, count, buf, len(buf)) if channels == 2 else
             lib.lame_encode_buffer(ctx, samples, None, count, buf, len(buf)))
        assert n >= 0
        data = bytearray(buf.raw[:n])
        n = lib.lame_encode_flush(ctx, buf, len(buf))
        assert n >= 0
        data += buf.raw[:n]
        n = lib.lame_get_lametag_frame(ctx, buf, len(buf))
        # LAME omits the tag on configurations whose first frame cannot hold it.
        assert n <= len(data)
        data[:n] = buf.raw[:n]
        path = directory / (name + ".mp3")
        path.write_bytes(data)
        return path, count
    finally:
        lib.lame_close(ctx)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lame", type=Path, required=True, help="installed libmp3lame shared library")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--fetch-fate", action="store_true")
    p.add_argument("--fetch-minimp3", action="store_true")
    args = p.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    if args.fetch_fate:
        fate_samples(args.out)
    if args.fetch_minimp3:
        minimp3_samples(args.out)
    lib = lame_library(args.lame)
    print("LAME", lib.get_lame_version().decode())
    for case in CASES:
        print(*encode(lib, case, args.out))
