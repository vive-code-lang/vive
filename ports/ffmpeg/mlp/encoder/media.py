"""Re-encode PCM from four upstream FATE fixtures with both registered encoders."""
import argparse
import json
from pathlib import Path
import subprocess

SOURCES = (("lossless-audio/luckynight-partial.mlp", "mlp", 2),
           ("lossless-audio/truehd_5.1.raw", "truehd", 6),
           ("truehd/ticket-1726-monocut.thd", "truehd", 1),
           ("truehd/atmos.thd", "truehd", 2))


def output(program, args, data=None):
    run = subprocess.run([program, "-v", "error", "-nostdin", *args],
                         input=data, capture_output=True, check=True)
    return run.stdout


def compare(stock, checked, samples):
    rows = []
    for name, demuxer, channels in SOURCES:
        pcm = output(stock, ["-f", demuxer, "-i", samples/name, "-map", "0:a:0", "-t", "0.23",
                             "-ar", "48000", "-ac", str(channels), "-f", "s32le", "pipe:1"])
        assert pcm and len(pcm) % (channels * 4) == 0, name
        for codec in ("mlp", "truehd"):
            # The registered encoders accept 24 meaningful bits in a 32-bit input.
            aligned = bytearray(pcm)
            aligned[::4] = bytes(len(aligned) // 4)
            args = ["-f", "s32le", "-ar", "48000", "-ac", str(channels), "-i", "pipe:0",
                    "-c:a", codec, "-strict", "experimental", "-flags", "+bitexact", "-f", codec, "pipe:1"]
            reference, packet = [output(program, args, aligned) for program in (stock, checked)]
            assert reference == packet, (name, codec)
            decoded = output(stock, ["-f", codec, "-i", "pipe:0", "-f", "s32le", "pipe:1"], packet)
            assert decoded[:len(aligned)] == aligned and not any(decoded[len(aligned):]), (name, codec)
            rows.append((name, codec, channels, len(aligned) // (4*channels), len(packet)))
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    parser.add_argument("samples", type=Path)
    opts = parser.parse_args()
    print(json.dumps(compare(opts.stock, opts.checked, opts.samples)))
