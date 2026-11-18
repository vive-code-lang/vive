"""Compare registered AAC access units, audio clocks and decoder output with stock."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import math
from pathlib import Path
import struct
import subprocess


def pcm(channels, rate):
    frames = 1024 * 9 + 89
    audio = bytearray()
    for n in range(frames):
        for ch in range(channels):
            t = n / rate
            v = math.sin(t * 2 * math.pi * (127 + 31 * ch)) * 0.19
            if n // 384 % 3 == 1:
                v += math.sin(t * 2 * math.pi * 1777) * (0.25 if not ch % 2 else -0.25)
            if n % 2057 == ch:
                v = (0.91 if ch % 2 else -0.91)
            audio.extend(struct.pack("<f", v))
    return audio


def cases():
    for coder in ("fast", "twoloop"):
        for channels, rate in ((1, 8000), (2, 44100), (2, 48000), (6, 48000)):
            yield coder, channels, rate, "default", []
        for label, flags in (("qscale", ["-q:a", "2"]),
                             ("mono-tools-off", ["-aac_pns", "0", "-aac_tns", "0", "-aac_ms", "0", "-aac_is", "0"]),
                             ("forced-ms", ["-aac_ms", "1", "-aac_tns", "1", "-cutoff", "12000"]),
                             ("strict-rate", ["-bt", "0", "-b:a", "96000"]),
                             ("bitexact", ["-flags:a", "+bitexact", "-fflags", "+bitexact"])):
            yield coder, 2, 44100, label, flags


def command(exe, args, data):
    return subprocess.check_output([exe, "-nostdin", "-v", "error", "-xerror", *args], input=data,
                                   stderr=subprocess.PIPE)


def packets(product, bitstream):
    out = subprocess.check_output([product / "ffprobe", "-v", "error", "-f", "aac",
                                  "-show_entries", "packet=size,duration,pts,dts,flags", "-of", "json", "pipe:0"],
                                 input=bitstream)
    return json.loads(out)["packets"]


def compare(arms, item):
    coder, channels, rate, name, flags = item
    data = pcm(channels, rate)
    options = ["-f", "f32le", "-ar", str(rate), "-ac", str(channels), "-i", "pipe:0", "-c:a", "aac",
               "-aac_coder", coder, "-threads", "1", "-b:a", str(56000 * channels), *flags, "-f", "adts", "pipe:1"]
    streams = [command(arm / "ffmpeg", options, data) for arm in arms]
    assert streams[0] == streams[1] and streams[0], (coder, channels, rate, name, "ADTS")
    records = [packets(arm, stream) for arm, stream in zip(arms, streams)]
    assert records[0] == records[1] and sum(int(p["size"]) for p in records[0]) == len(streams[0])
    decoded = [command(arm / "ffmpeg", ["-f", "aac", "-i", "pipe:0", "-c:a", "pcm_s16le", "-f",
                                       "s16le", "pipe:1"], stream) for arm, stream in zip(arms, streams)]
    assert decoded[0] == decoded[1] and decoded[0]
    return dict(coder=coder, channels=channels, rate=rate, mode=name, packets=len(records[0]),
                encoded_bytes=len(streams[0]), decoded_pcm_bytes=len(decoded[0]))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "report"):
        p.add_argument("--" + name, type=Path, required=True)
    args = p.parse_args()
    arms = [args.stock.resolve(), args.vive.resolve()]
    with ThreadPoolExecutor() as pool:
        result = list(pool.map(lambda item: compare(arms, item), cases()))
    args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(len(result), "stock-matched encodes;", sum(row["packets"] for row in result), "access units")
