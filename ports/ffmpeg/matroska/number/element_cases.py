"""Public Matroska streams containing scalar data, owned strings, attachments and nested tags."""
import argparse
import json
from pathlib import Path
import struct
import sys

PORT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PORT))
from matroska.check import block, cluster, element, uint
from matroska.lacing.check import observe


def document(rate, name, private, depth=0, signed_time=b"\xff", nested=True):
    head = element(0x1a45dfa3, element(0x4282, b"matroska"))
    info = element(0x1549a966, uint(0x2ad7b1, 1000000) + element(0x7ba9, b"Study"))
    audio = element(0xb5, rate) + uint(0x9f, 1) + uint(0x6264, 16)
    track = uint(0xd7, 3) + uint(0x73c5, 7) + uint(0x83, 2) + element(0x86, b"A_PCM/INT/LIT")
    track += element(0x536e, name) + element(0x63a2, private) + element(0xe1, audio)
    tracks = element(0x1654ae6b, element(0xae, track))
    entry = element(0xa1, block(3, 0, 0, bytes(range(16)))) + element(0x75a2, signed_time)
    payload = cluster(element(0xa0, entry), 0)
    attachment = element(0x466e, b"asset.bin") + element(0x4660, b"application/octet-stream")
    attachment += element(0x465c, b"dat\0a") + uint(0x46ae, 21)
    attachments = element(0x1941a469, element(0x61a7, attachment))
    simple = element(0x45a3, b"value") + element(0x4487, b"metadata")
    for n in range(depth):
        simple = element(0x45a3, f"level{n}".encode()) + element(0x67c8, simple)
    tags = element(0x1254c367, element(0x7373, element(0x67c8, simple))) if nested else b""
    return head + element(0x18538067, info + tracks + tags + attachments + payload)


def grade(stock, checked):
    valid = 0
    bad = 0
    for rate, hz in ((b"", 8000), (struct.pack(">f", 8000), 8000), (struct.pack(">d", 44100), 44100)):
        for name, private in ((b"first", b""), ("Étude".encode(), b"\0\xffformat\0")):
            for depth in (0, 2):
                data = document(rate, name, private, depth)
                args = ["-f", "matroska", "-i", "pipe:0", "-show_packets", "-show_streams", "-show_format",
                        "-show_data", "-of", "json"]
                expected, actual = (observe(arm / "ffprobe", args, data) for arm in (stock, checked))
                assert actual == expected, (rate, name, depth)
                status, body, log = actual
                output = json.loads(body)
                assert status == 0 and output["packets"][0]["size"] == "16", log
                assert output["streams"][0]["sample_rate"] == str(hz)
                assert output["streams"][0]["tags"]["title"] == name.decode()
                assert output["streams"][1]["tags"]["filename"] == "asset.bin"
                valid += 1
    source = document(struct.pack(">f", 48000), b"track label", b"data" * 30)
    offset = source.index(b"data" * 3)
    damaged = [document(b"bad", b"A", b"x"), document(b"\0" * 4, b"B", b"x", 25),
               *(source[:i] for i in (source.index(b"track label") + 1, offset + 1, offset + 70))]
    for data in damaged:
        args = ["-f", "matroska", "-i", "pipe:0", "-show_packets", "-show_streams", "-of", "json"]
        ref, got = (observe(arm / "ffprobe", args, data) for arm in (stock, checked))
        assert ref == got, (ref, got)
        assert ref[0] or ref[2], "damaged element did not reach a diagnostic"
        bad += 1
    return {"complete_documents": valid, "damaged_documents": bad}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--stock", type=Path, required=True)
    cli.add_argument("--checked", type=Path, required=True)
    cli.add_argument("--report", type=Path)
    args = cli.parse_args()
    output = json.dumps(grade(args.stock, args.checked), indent=2) + "\n"
    if args.report:
        args.report.write_text(output)
    print(output, end="")
