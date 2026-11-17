"""Exercise nested defaults, repeated level-one entries and their owned metadata."""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from matroska.check import block, cluster, element, uint
from matroska.lacing.check import observe


def tags(entries):
    return element(0x1254c367, b"".join(element(0x7373, simple(path, value)) for path, value in entries))


def simple(path, value):
    name, *rest = path
    body = element(0x45a3, name.encode())
    body += simple(rest, value) if rest else element(0x4487, value.encode())
    return element(0x67c8, body)


def attachment(n):
    def item(i):
        return element(0x61a7, element(0x466e, f"sample-{i}.txt".encode()) +
                       element(0x4660, b"text/plain") + element(0x465c, bytes([i, 32, 65])) + uint(0x46ae, 15+i))
    return element(0x1941a469, b"".join(item(i) for i in range(n)))


def document(mode):
    head = element(0x1a45dfa3, element(0x4282, b"matroska"))
    info = element(0x1549a966, element(0x7ba9, b"Metadata traversal"))
    entry = uint(0xd7, 1) + uint(0x73c5, 3) + uint(0x83, 2) + element(0x86, b"A_PCM/INT/LIT")
    track = element(0x1654ae6b, element(0xae, entry + element(0xe1, uint(0x6264, 16))))
    packets = cluster(element(0xa3, block(1, 0, 0, b"\0\1\2\3")), 0)
    repeat = tags([(("part", "name"), "original"), (("part", "note"), "nested")])
    tail = tags([(("ENDING",), "second section")])
    if mode == "empty-nest":
        repeat = element(0x1254c367, element(0x7373, element(0x67c8, b"")))
    if mode == "deep":
        repeat = tags([((*(f"n{i}" for i in range(26)), "leaf"), "too deep")])
    if mode == "no-tags":
        repeat = tail = b""
    assets = attachment(3)
    payload = info + track + repeat + assets + tail + packets
    if mode in ("seekheads", "invalid-index-target"):
        def index(at, target):
            row = element(0x53ab, target) + element(0x53ac, at.to_bytes(4, "big"))
            return element(0x114d9b74, element(0x4dbb, row))
        target = b"\x12\x54\xc3\x67" if mode == "seekheads" else b"\x00\x00\x00\x01"
        shift = 2 * len(index(0, target))
        entries = index(shift + len(info + track), target) + index(shift + len(info + track + repeat + assets), target)
        payload = entries + payload
    if mode == "empty-levels":
        payload = info + element(0x1254c367, b"") + track + element(0x1941a469, b"") + packets
    if mode == "truncated-child":
        payload = payload[:payload.index(b"sample-1.txt") + 3]
    return head + element(0x18538067, payload)


def grade(stock, checked, work):
    work.mkdir(parents=True, exist_ok=True)
    reports = {}
    for mode in ("nested", "no-tags", "empty-levels", "empty-nest", "seekheads",
                 "invalid-index-target", "truncated-child", "deep"):
        wire = document(mode)
        path = work / (mode + ".mkv")
        path.write_bytes(wire)
        for transport, source, data in (("file", path, None), ("pipe", "pipe:0", wire)):
            query = ["-f", "matroska", "-i", source, "-show_format", "-show_streams", "-show_packets",
                     "-show_data", "-of", "json"]
            native, surface = (observe(root / "ffprobe", query, data) for root in (stock, checked))
            assert native == surface, (mode, transport, native, surface)
            status, output, diagnostics = native
            media = json.loads(output)
            if mode in ("truncated-child", "deep"):
                assert status or diagnostics, mode
            else:
                assert status == 0 and len(media["packets"]) == 1, (mode, transport)
                assert media["streams"][0]["sample_rate"] == "8000"
                if mode in ("nested", "seekheads"):
                    assert media["format"]["tags"]["ENDING"] == "second section"
                    assert [s["tags"]["filename"] for s in media["streams"][1:]] == [f"sample-{i}.txt" for i in range(3)]
            reports[f"{mode}-{transport}"] = {"status": status, "streams": len(media.get("streams", []))}
    return {"comparisons": len(reports), "documents": reports}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "checked", "work", "report"):
        parser.add_argument("--" + name, type=Path, required=True)
    a = parser.parse_args()
    result = grade(a.stock, a.checked, a.work)
    a.report.write_text(json.dumps(result, indent=2) + "\n")
    print(result["comparisons"], "matched public schema reads")
