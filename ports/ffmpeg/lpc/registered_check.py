"""Compare encoded packet boundaries and bytes through the libavcodec LPC clients."""
import argparse
import json
from pathlib import Path
import random
import struct
import subprocess
from typing import NamedTuple


def samples(channels):
    rng = random.Random(259)
    payload = bytearray()
    for i in range(24631):
        ramp = (i * 73 % 24000) - 12000
        transient = rng.randrange(-14000, 14001) if (i // 257) % 4 == 2 else 0
        left = ramp + transient
        payload += struct.pack("<h", left)
        if channels == 2:
            payload += struct.pack("<h", left // 2 + ((i * 19 % 6000) - 3000))
    return bytes(payload)


class Encoding(NamedTuple):
    codec: str
    rate: int
    channels: int
    options: tuple[str, ...] = ()
    sample_count: int = 24631


CASES = (
    Encoding("flac", 48000, 2, ()),
    Encoding("flac", 48000, 1, ("-lpc_type", "cholesky", "-lpc_passes", "3")),
    Encoding("alac", 44100, 2, ("-compression_level", "2")),
    Encoding("alac", 44100, 2, ("-compression_level", "1", "-min_prediction_order", "1", "-max_prediction_order", "30")),
    Encoding("mlp", 48000, 2, ()),
    Encoding("truehd", 48000, 2, ()),
    Encoding("real_144", 8000, 1, ()),
    Encoding("comfortnoise", 8000, 1, ()),
    Encoding("aac", 48000, 2, ("-aac_tns", "1")),
    Encoding("alac", 44100, 2, ("-min_prediction_order", "4", "-max_prediction_order", "6"), 1),
)


def compare(stock, candidate):
    inputs = {channels: samples(channels) for channels in (1, 2)}
    results = []
    for codec, rate, channels, options, sample_count in CASES:
        pcm = inputs[channels][:2 * channels * sample_count]
        arguments = ["-v", "error", "-fflags", "+bitexact", "-f", "s16le", "-ar", str(rate),
                     "-ac", str(channels), "-i", "pipe:0", "-map", "0:a:0",
                     "-c:a", codec, "-threads", "1", "-strict", "-2",
                     *options, "-flags", "+bitexact", "-f", "framecrc", "pipe:1"]
        def encode(program, muxer):
            return subprocess.run([program, *arguments[:-2], muxer, "pipe:1"], input=pcm,
                                  stdout=subprocess.PIPE, check=True).stdout
        expected = encode(stock, "framecrc")
        actual = encode(candidate, "framecrc")
        records = [line for line in expected.splitlines() if line.startswith(b"0,")]
        if not records or actual != expected:
            raise ValueError((codec, options, "packet mismatch", len(records)))
        payload = encode(stock, "data")
        if not payload or encode(candidate, "data") != payload:
            raise ValueError((codec, options, "encoded payload mismatch"))
        results.append({"codec": codec, "options": list(options), "samples": sample_count, "packets": len(records),
                        "encoded_bytes": len(payload)})
    return results


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--candidate", type=Path, required=True)
    args = p.parse_args()
    print(json.dumps(compare(args.stock, args.candidate), indent=2))
