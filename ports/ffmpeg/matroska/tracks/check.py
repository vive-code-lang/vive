"""Compare registered Matroska track admission, metadata, clocks and cropping."""
import argparse
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.check import block, cluster, element, uint
from matroska.lacing.check import observe


def fp(tag, value):
    return element(tag, struct.pack(">d", value))


def track(n, kind, codec, fields=b"", private=None, language=None):
    body = uint(0xd7, n) + uint(0x73c5, n + 100) + uint(0x83, kind)
    for tag, val in ((0x86, codec), (0x63a2, private), (0x22b59c, language)):
        if val is not None:
            body += element(tag, val)
    return element(0xae, body + fields)


def video(width=32, height=20, crop=(0, 0, 0, 0), display=(0, 40, 20), extra=b""):
    fields = uint(0xb0, width) + uint(0xba, height)
    fields += b"".join(uint(tag, val) for tag, val in zip((0x54cc, 0x54dd, 0x54bb, 0x54aa), crop))
    if display:
        fields += b"".join(uint(tag, val) for tag, val in zip((0x54b2, 0x54b0, 0x54ba), display))
    return element(0xe0, fields + extra)


def audio(rate=44100, output=None):
    fields = fp(0xb5, rate) + uint(0x9f, 2) + uint(0x6264, 16)
    if output is not None:
        fields += fp(0x78b5, output)
    return element(0xe1, fields)


def movie(rows, scale=1000000):
    doc = element(0x1a45dfa3, element(0x4282, b"matroska"))
    info = element(0x1549a966, uint(0x2ad7b1, scale) + element(0x4d80, b"Vive"))
    tracks = element(0x1654ae6b, b"".join(rows))
    packet = cluster(element(0xa3, block(1, 0, 0x80, bytes(12))), 0)
    return doc + element(0x18538067, info + tracks + packet)


def cases():
    good = track(1, 2, b"A_PCM/INT/LIT", audio())
    yield "audio", movie([good])
    yield "track-order", movie([good, track(2, 16, b"V_VP9"), track(3, 2, b"V_VP9"),
                                track(4, 17, b"S_TEXT/UTF8", language=b"eng"), track(5, 33, b"D_WEBVTT/METADATA")])
    yield "unknown", movie([track(1, 1, b"V_PRIVATE", video(), b"\0\xff\x7f")])
    for name, fields in (("crop", video(crop=(2, 3, 1, 4), display=None)), ("empty", video(0, 0)),
                         ("no-height", video(32, 0)), ("bad-crop", video(crop=(30, 2, 0, 0))),
                         ("rate", video(extra=fp(0x2383e3, 24000 / 1001))),
                         ("duration", video(extra=fp(0x2383e3, 200)) + uint(0x23e383, 33333))):
        yield name, movie([track(1, 1, b"V_VP9", fields)])
    for name, rate, out in (("negative", -12, 0), ("nan", float("nan"), None),
                            ("overflow", 2147483648, 48000), ("explicit", 24000, 48000)):
        yield name, movie([track(1, 2, b"A_PCM/INT/LIT", audio(rate, out))])
    for name, scale in (("tiny-clock", 0.009), ("minimum-clock", 0.01), ("large-clock", 5000.0)):
        yield name, movie([track(1, 2, b"A_PCM/INT/LIT", audio() + fp(0x23314f, scale))])
    flags = b"".join(uint(tag, 1) for tag in (0x88, 0x55aa, 0x55ab, 0x55ac, 0x55ad, 0x55af))
    for role in ("CAPTIONS", "DESCRIPTIONS", "METADATA", "SUBTITLES"):
        yield role, movie([track(1, 33, b"D_WEBVTT/" + role.encode(), flags + uint(0x55ae, 0), language=b"und")])
    yield "arib", movie([track(1, 17, b"S_ARIBSUB", flags, b"\x31\0\x08")])
    yield "arib-unknown", movie([track(1, 17, b"S_ARIBSUB", flags, b"\x32\0\x12")])


def grade(stock, checked, work):
    work.mkdir(parents=True, exist_ok=True)
    rows = {}
    for name, data in cases():
        path = work / (name + ".mkv")
        path.write_bytes(data)
        for strict in ((False, True) if name in ("empty", "no-height", "bad-crop") else (False,)):
            mode = ["-strict", "strict"] if strict else []
            for via, src, payload in (("file", path, None), ("pipe", "pipe:0", data)):
                args = ["-loglevel", "warning", *mode, "-f", "matroska", "-fflags", "+noparse+nofillin",
                        "-show_streams", "-show_packets", "-show_data", "-of", "json", src]
                expected, actual = (observe(arm / "ffprobe", args, payload) for arm in (stock, checked))
                assert expected == actual, (name, via, strict, expected, actual)
                rc, output, log = actual
                streams = json.loads(output).get("streams", [])
                if name in ("bad-crop", "large-clock") or (strict and name in ("empty", "no-height")):
                    assert rc != 0, (name, strict, log)
                if name in ("audio", "arib", "track-order"):
                    assert rc == 0 and streams, (name, log)
                rows[f"{name}-{via}-{int(strict)}"] = (rc, len(streams))
    return {"comparisons": len(rows), "status_and_streams": rows}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("stock", "checked", "work", "report"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    result = grade(args.stock, args.checked, args.work)
    args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(result["comparisons"], "paired registered track reads")
