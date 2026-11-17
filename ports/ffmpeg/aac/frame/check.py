"""Compare public AAC packet decoding, output references and per-packet configuration."""
import argparse
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from aac.parser.check import frames, run
from upstream.avcodec_client import compile_client


def packet(data=b"", *, extra=b"", mono=255, op=0):
    return struct.pack("<IIBBxx", len(data), len(extra), mono, op) + data + extra


def bits(text):
    text = "".join(text.split())
    padded = text + "0" * (-len(text) % 8)
    return int(padded, 2).to_bytes(len(padded) // 8, "big")


def check(stock, vive, out):
    out.mkdir(exist_ok=True, parents=True)
    clients = [compile_client(build, HERE / "client.c", out / name, flags=("-std=c17",))
               for name, build in (("stock", stock), ("vive", vive))]
    pcm = b"".join(struct.pack("<hh", (i * 43 & 32767) - 16384, (i * 97 & 32767) - 16384)
                   for i in range(7000))
    total = contexts = 0
    for parser, mux, decoders in (("aac", "adts", ("aac", "aac_fixed")), ("latm", "latm", ("aac_latm",))):
        wire = run(stock / "ffmpeg", "-v", "error", "-f", "s16le", "-ar", "48000", "-ac", "2",
                   "-i", "pipe:0", "-c:a", "aac", "-b:a", "96k", "-f", mux, "pipe:1", input=pcm)
        first, second, third, *_ = list(frames(parser, wire))
        scripts = [
            [packet(first), packet(second), packet(third), packet(op=3)],
            [packet(first), packet(second, op=2), packet(third), packet(first, op=1)],
            [packet(first + bytes(16)), packet(second + third), packet(third, mono=1)],
            [packet(first), packet(second, extra=b"\x00"), packet(third), packet(first, op=1)],
            [packet(first), packet(second, extra=b"\x11\x90", mono=1), packet(third, mono=0)],
        ]
        for n in (1, 2, 3, 6, 7, len(first) // 2, len(first) - 1):
            scripts.append([packet(first[:n]), packet(first, op=1), packet(second)])
        if parser == "aac":
            # A dynamic-range record may consume more bytes than the enclosing fill declared.
            for payload in ("110 0001 1011 0000 10000000 111",
                            "110 0001 1011 101111111 001 00000000 111",
                            "110 0000 111", "100 0011 1 00000000 111",
                            "100 0000 0 11111111 00000010 111"):
                scripts.append([packet(first), packet(bits(payload)), packet(second)])
            raw = first[7:]
            for suffix in (b"", b"\x00\x00", b"\xe0", b"\xcf\xff", b"\x9f\xff\xff"):
                scripts.append([packet(raw, extra=b"\x11\x90"), packet(suffix + raw), packet(second)])
        for decoder in decoders:
            for mode in (-1, 1, 2):
                for index, sequence in enumerate(scripts):
                    data = b"".join(sequence)
                    transcripts = [run(binary, decoder, str(mode), input=data) for binary in clients]
                    if transcripts[0] != transcripts[1]:
                        for tag, trace in zip(("stock", "vive"), transcripts):
                            (out / f"{decoder}-{mode}-{index}-{tag}.bin").write_bytes(trace)
                        raise ValueError(f"{decoder}, dual mono {mode}, sequence {index} differs")
                    contexts += 1
                    total += len(transcripts[0])
    print(f"{contexts} public AAC frame contexts matched {total} bytes of PCM and decoder state")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    check(args.stock.resolve(), args.vive.resolve(), args.out.resolve())
