# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""The original 64e5a9889 metadata_fixtures.py LAME 3.100 input generator."""
import ctypes as C
import ctypes.util
import math
import random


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


def encode_lame(directory, name, gain_shift, vbr):
    lib = lame_library(ctypes.util.find_library("mp3lame"))
    for key in ("findReplayGain", "decode_on_the_fly"):
        getattr(lib, "lame_set_" + key).argtypes = [C.c_void_p, C.c_int]
    rate, channels = 44100, 2
    count, pcm = audio(rate, channels)
    if gain_shift:
        for i in range(len(pcm)):
            pcm[i] >>= gain_shift
    ctx = lib.lame_init()
    try:
        for key, value in (("num_channels", channels), ("in_samplerate", rate), ("out_samplerate", rate),
                           ("mode", 1), ("brate", 128), ("VBR", 4 if vbr else 0), ("VBR_q", 4),
                           ("quality", 2), ("bWriteVbrTag", 1), ("findReplayGain", 1), ("decode_on_the_fly", 1)):
            assert getattr(lib, "lame_set_" + key)(ctx, value) == 0
        assert lib.lame_init_params(ctx) == 0
        buf = C.create_string_buffer(count*3+7200)
        out = bytearray()
        for _ in range(12):
            n = lib.lame_encode_buffer_interleaved(ctx, pcm, count, buf, len(buf))
            assert n >= 0
            out += buf.raw[:n]
        n = lib.lame_encode_flush(ctx, buf, len(buf))
        assert n >= 0
        out += buf.raw[:n]
        n = lib.lame_get_lametag_frame(ctx, buf, len(buf))
        assert n > 0
        out[:n] = buf.raw[:n]
        path = directory/(name+".mp3")
        path.write_bytes(out)
        return path
    finally:
        lib.lame_close(ctx)
