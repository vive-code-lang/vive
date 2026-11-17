"""Compare the public AAC and LATM parsers and decoded PCM with stock FFmpeg."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avcodec_client import compile_client


def run(tool, *args, input=None):
    return subprocess.run([tool, *args], input=input, capture_output=True, check=True).stdout


def frames(codec, data):
    at = 0
    while at < len(data):
        if codec == "aac":
            length = (data[at + 3] & 3) << 11 | data[at + 4] << 3 | data[at + 5] >> 5
        else:
            length = 3 + ((data[at + 1] & 31) << 8 | data[at + 2])
        if length <= 0 or at + length > len(data):
            raise ValueError(f"invalid generated {codec} frame at {at}")
        yield data[at:at + length]
        at += length


def check(stock, checked, out):
    out.mkdir(parents=True, exist_ok=True)
    clients = [compile_client(build, HERE / "client.c", out / (tag + "-parser"), flags=("-std=c17",))
               for build, tag in ((stock, "stock"), (checked, "vive"))]
    pcm = b"".join(struct.pack("<hh", ((i * 109) & 32767) - 16384, ((i * 241) & 32767) - 16384)
                   for i in range(12000))
    counts = [0, 0, 0]
    for codec, container in (("aac", "adts"), ("latm", "latm")):
        data = run(stock / "ffmpeg", "-v", "error", "-f", "s16le", "-ar", "48000", "-ac", "2",
                   "-i", "pipe:0", "-c:a", "aac", "-b:a", "96k", "-f", container, "pipe:1", input=pcm)
        packets = list(frames(codec, data))
        assert len(packets) > 2
        prefix = b"".join(packets[:3])
        cases = [(True, packets, -1), (False, packets, -1)]
        for stride in (1, 5, 7, 31, 129, len(prefix)):
            cases.append((False, [prefix[i:i + stride] for i in range(0, len(prefix), stride)], -1))
        for cut in sorted({1, 2, 3, 6, 7, *(len(packets[0]) + j for j in (-2, -1, 0, 1, 2))}):
            cases.extend(((False, [prefix[:cut], prefix[cut:]], -1),
                          (False, [b"junk" + prefix[:cut], prefix[cut:cut + 3], prefix[cut + 3:]], -1),
                          (False, [prefix[:cut], prefix[cut:]], 0)))
        for complete, parts, refused in cases:
            chunks = [*parts, b"", b""]
            script = "".join(f"{i * 100 - 7} {i * 100 - 13} {i * 197} {int(i == refused)} {part.hex()}\n"
                             for i, part in enumerate(chunks)).encode()
            traces = [run(client, codec, str(int(complete)), input=script) for client in clients]
            if traces[0] != traces[1]:
                for tag, trace in zip(("stock", "vive"), traces):
                    (out / f"{tag}-{codec}-mismatch.txt").write_bytes(trace)
                raise ValueError(f"{codec} trace differs on case {counts[0]}")
            if complete:
                got = [bytes.fromhex(line.rsplit(" bytes ", 1)[1]) for line in traces[0].decode().splitlines()]
                assert [packet for packet in got if packet] == packets
            counts[0] += 1
            counts[1] += len(traces[0].splitlines())
        for decoder in (("aac", "aac_fixed") if codec == "aac" else ("aac_latm",)):
            args = ["-v", "error", "-c:a", decoder, "-f", "aac" if codec == "aac" else "loas",
                    "-i", "pipe:0", "-f", "s16le", "pipe:1"]
            decoded = [run(build / "ffmpeg", *args, input=data) for build in (stock, checked)]
            assert decoded[0] == decoded[1] and len(decoded[0]) >= len(pcm), decoder
            counts[2] += len(decoded[0])
    print(f"{counts[0]} parser contexts, {counts[1]} observations and {counts[2]} decoded PCM bytes matched")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "out"):
        p.add_argument("--" + name, type=Path, required=True)
    a = p.parse_args()
    check(a.stock.resolve(), a.vive.resolve(), a.out.resolve())
