"""Resolve every SeekHead and Cue entry, then seek to the matching packets with stock FFprobe."""
import argparse
import json
from pathlib import Path
import subprocess

from check_readers import CLUSTER, SEGMENT, element

SEEKHEAD, INFO, TRACKS, TAGS, CUES = 0x114d9b74, 0x1549a966, 0x1654ae6b, 0x1254c367, 0x1c53bb6b


def children(data, start, limit):
    while start < limit:
        tag, body, end = element(data, start, limit)
        assert end is not None
        yield tag, start, body, end
        start = end


def numbers(data, start, end):
    return {tag: int.from_bytes(data[a:b], "big") for tag, _, a, b in children(data, start, end)}


def inspect(ffprobe, path):
    data = path.read_bytes()
    header = element(data, 0, len(data))
    tag, segment, limit = element(data, header[2], len(data))
    assert tag == SEGMENT and limit == len(data)
    roots = list(children(data, segment, limit))
    assert roots[0][0] == SEEKHEAD
    targets = {tag: at-segment for tag, at, _, _ in roots if tag in (INFO, TRACKS, TAGS, CUES)}
    entries = {}
    for tag, _, a, b in children(data, roots[0][2], roots[0][3]):
        assert tag == 0x4dbb
        fields = numbers(data, a, b)
        assert fields[0x53ab] not in entries
        entries[fields[0x53ab]] = fields[0x53ac]
    assert entries == targets

    keys, cues = [], []
    for tag, at, a, b in roots:
        if tag == CLUSTER:
            base = None
            for child, pos, body, end in children(data, a, b):
                if child == 0xe7:
                    base = int.from_bytes(data[body:end], "big")
                elif child == 0xa3:
                    # The live profile uses the canonical one-byte video TrackNumber 1.
                    if data[body] == 0x81 and data[body+3] & 0x80:
                        ticks = base + int.from_bytes(data[body+1:body+3], "big", signed=True)
                        if ticks >= 0:
                            keys.append((ticks, at-segment, pos-a, body))
        elif tag == CUES:
            for point, _, start, stop in children(data, a, b):
                assert point == 0xbb
                fields = {t: (p,q) for t,_,p,q in children(data, start, stop)}
                p, q = fields[0xb3]
                ticks = int.from_bytes(data[p:q], "big")
                positions = numbers(data, *fields[0xb7])
                assert positions[0xf7] == 1
                cues.append((ticks, positions[0xf1], positions[0xf0]))
    assert cues == [key[:3] for key in keys]
    seeks = []
    for ticks, _, _, body in keys:
        interval = f"{ticks//1000}.{ticks%1000:03}%+#1"
        report = subprocess.run([ffprobe, "-v", "error", "-select_streams", "v:0",
                                 "-read_intervals", interval, "-show_packets", "-show_entries",
                                 "packet=pts,pos,flags", "-of", "json", path],
                                capture_output=True, check=True)
        assert not report.stderr, report.stderr
        first, = json.loads(report.stdout)["packets"]
        assert (int(first["pts"]), int(first["pos"]), "K" in first["flags"]) == (ticks, body, True)
        seeks.append({"interval":interval, "expected_block_body":body, "packet":first})
    return {"seek_entries": len(entries), "clusters": sum(t == CLUSTER for t, *_ in roots),
            "resolved_cues": cues, "successful_keyframe_seeks": len(seeks), "stock_seeks":seeks}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ffprobe", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("files", nargs="+", type=Path)
    args = parser.parse_args()
    rows = {p.name: inspect(args.ffprobe, p) for p in args.files}
    args.report.write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} files, {sum(r['successful_keyframe_seeks'] for r in rows.values())} keyframe seeks")
