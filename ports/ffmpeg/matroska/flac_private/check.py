"""Compare registered Matroska FLAC private data, channel masks and packet views."""
import argparse
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.check import block, cluster, element, uint
from matroska.lacing.check import observe


def info(kind=0, length=34, magic=b"fLaC"):
    layout = (44100 << 44) | (1 << 41) | (15 << 36) | 4096
    return magic + bytes([kind]) + length.to_bytes(3, "big") + struct.pack(">HH", 4096, 4096) + bytes(6) + layout.to_bytes(8, "big") + bytes(16)


def meta(kind, payload, length=None):
    return bytes([kind]) + (len(payload) if length is None else length).to_bytes(3, "big") + payload


def comment(*values):
    tags = [b"WAVEFORMATEXTENSIBLE_CHANNEL_MASK=" + value for value in values]
    return struct.pack("<II", 0, len(tags)) + b"".join(struct.pack("<I", len(tag)) + tag for tag in tags)


def movie(private):
    doc = element(0x1a45dfa3, element(0x4282, b"matroska"))
    track = uint(0xd7, 3) + uint(0x73c5, 5) + uint(0x83, 2) + element(0x86, b"A_FLAC")
    track += element(0x63a2, private) + element(0xe1, element(0xb5, struct.pack(">d", 44100)) + uint(0x9f, 2))
    tracks = element(0x1654ae6b, element(0xae, track))
    packet = cluster(element(0xa3, block(3, 0, 0x80, b"\xff\xf8\x70\x18")), 0)
    return doc + element(0x18538067, element(0x1549a966, uint(0x2ad7b1, 1000000)) + tracks + packet)


def cases():
    yield "plain", info()
    yield "short", info()[:-1]
    yield "wrong-first-type", info(1)
    yield "noncanonical-header", info(128, 3, b"wire")
    for name, mask in (("stereo", b"3"), ("hex", b"0x3f"), ("octal", b"017"), ("suffix", b"  +7?"),
                       ("zero", b"0"), ("negative", b"-1"), ("high", b"0x40000"),
                       ("overflow", b"99999999999999999999999")):
        yield name, info() + meta(132, comment(mask))
    yield "after-last", info(128) + meta(129, b"ignored") + meta(132, comment(b"0x37"))
    yield "second-comment", info() + meta(132, comment(b"3")) + meta(4, comment(b"0x3f"))
    yield "cut-block", info() + meta(4, comment(b"15"), 0xffffff)
    yield "cut-header", info() + b"\x04\x00\x00"
    yield "bad-comment", info() + meta(4, b"short")
    yield "no-mask", info() + meta(4, comment())


def grade(stock, checked, work, sample):
    work.mkdir(parents=True, exist_ok=True)
    paths = []
    for name, private in cases():
        path = work / (name + ".mka")
        path.write_bytes(movie(private))
        paths.append((name, path))
    if sample:
        paths.append(("upstream-channel-layouts", sample))
    result = {}
    for name, path in paths:
        for transport, src, data in (("file", path, None), ("pipe", "pipe:0", path.read_bytes())):
            opts = ["-loglevel", "warning", "-f", "matroska", "-fflags", "+noparse+nofillin",
                    "-show_streams", "-show_packets", "-show_data", "-of", "json", src]
            expected, actual = (observe(arm / "ffprobe", opts, data) for arm in (stock, checked))
            assert actual == expected, (name, transport, expected[0], actual[0], expected[2], actual[2])
            rc, out, log = actual
            assert rc == 0, (name, transport, log)
            streams = json.loads(out)["streams"]
            if name == "short" or name == "wrong-first-type":
                assert b"Invalid FLAC private data" in log
            elif name in ("zero", "negative", "high", "overflow"):
                assert b"Invalid value of WAVEFORMATEXTENSIBLE_CHANNEL_MASK" in log
            if name == "upstream-channel-layouts":
                assert len(streams) > 1 and len({s.get("channel_layout") for s in streams}) > 1
            result[f"{name}-{transport}"] = [s.get("channel_layout") for s in streams]
    return {"comparisons": len(result), "channel_layouts": result}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "checked", "work", "report"):
        parser.add_argument("--" + key, required=True, type=Path)
    parser.add_argument("--sample", type=Path)
    args = parser.parse_args()
    rows = grade(args.stock, args.checked, args.work, args.sample)
    args.report.write_text(json.dumps(rows, indent=2) + "\n")
    print(rows["comparisons"], "paired Matroska FLAC reads")
