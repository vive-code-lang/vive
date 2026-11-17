"""Compare Matroska frame data, block additions and skip samples through FFprobe."""
import argparse
import json
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.check import block, cluster, element, uint
from matroska.lacing.check import observe


def document(payload, extra, pad, maximum, webm=False):
    head = element(0x1a45dfa3, element(0x4282, b"webm" if webm else b"matroska"))
    track = uint(0xd7, 3) + uint(0x73c5, 9) + uint(0x83, 2) + element(0x86, b"A_PCM/INT/LIT")
    if maximum:
        track += uint(0x55ee, maximum)
    track += element(0xe1, element(0xb5, struct.pack(">d", 8000)) + uint(0x9f, 1) + uint(0x6264, 16))
    tracks = element(0x1654ae6b, element(0xae, track))
    info = element(0x1549a966, uint(0x2ad7b1, 1000000))
    contents = element(0xa1, block(3, 0, 0, payload)) + uint(0x9b, 4)
    if extra:
        rows = b"".join(element(0xa6, uint(0xee, id) + element(0xa5, data)) for id, data in extra)
        contents += element(0x75a1, rows)
    if pad:
        contents += element(0x75a2, pad.to_bytes(3, "big", signed=True))
    return head + element(0x18538067, info + tracks + cluster(element(0xa0, contents), 0))


def grade(stock, checked, work):
    work.mkdir(parents=True, exist_ok=True)
    records = {}
    for name, body, more, pad, maximum, webm in (
        ("plain", b"\x11\x22", [], 0, 0, False), ("start", b"\x11\x22", [], -125000, 0, False),
        ("end", b"\x11\x22", [], 125000, 0, False), ("empty", b"", [], 0, 0, False),
        ("side-only", b"", [(1, b"alpha")], 0, 1, False),
        ("undeclared", b"ab", [(1, b"x")], 0, 0, False),
        ("unmapped", b"ab", [(1, b"a"),(5, b"b")], -125000, 5, False),
        ("webm", b"ab", [(2, b"\0\xff")], 0, 0, True),
        ("empty-addition", b"ab", [(1,b""),(1,b"after")], 0, 1, False)):
        wire = document(body, more, pad, maximum, webm)
        path = work / (name + ".mkv")
        path.write_bytes(wire)
        for transport, src, data in (("file", path, None), ("pipe", "pipe:0", wire)):
            for strict in ("normal", "strict"):
                args = ["-loglevel", "warning", "-strict", strict, "-fflags", "+noparse+nofillin",
                        "-f", "matroska", "-show_packets", "-show_data", "-of", "json", src]
                native, checked_read = (observe(arm / "ffprobe", args, data) for arm in (stock, checked))
                assert native == checked_read, (name, strict, transport, native, checked_read)
                status, output, log = native
                packets = json.loads(output).get("packets", [])
                if name == "plain":
                    assert [p["size"] for p in packets] == ["2"]
                elif name == "empty":
                    assert not packets
                elif name in ("start", "end"):
                    side = packets[0]["side_data_list"][0]
                    assert side["skip_samples" if name == "start" else "discard_padding"] == 1
                elif name == "side-only":
                    assert packets[0]["size"] == "0" and packets[0]["side_data_list"]
                elif name == "undeclared":
                    assert b"Unexpected BlockAdditions" in log and bool(packets) == (strict == "normal")
                records[f"{name}-{transport}-{strict}"] = [status, len(packets)]
    return {"comparisons": len(records), "status_and_packets": records}


if __name__ == "__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    for field in ("stock","checked","work","report"):
        cli.add_argument("--"+field,type=Path,required=True)
    a=cli.parse_args()
    out=grade(a.stock,a.checked,a.work)
    a.report.write_text(json.dumps(out,indent=2)+"\n")
    print(out["comparisons"],"matched public packet and side-data reads")
