"""Open real muxer outputs in stock FFmpeg and the separate Vive Matroska demuxer."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from matroska.check import compare

SEGMENT = 0x18538067
CLUSTER = 0x1f43b675
LEVEL_ONE = {CLUSTER, 0x114d9b74, 0x1549a966, 0x1654ae6b, 0x1c53bb6b,
             0x1254c367, 0x1941a469, 0x1043a770}


def element(data, at, limit):
    def vint(pos):
        width = 9 - data[pos].bit_length()
        assert 1 <= width <= 8 and pos + width <= limit
        return int.from_bytes(data[pos:pos+width], "big"), width

    tag, id_width = vint(at)
    raw, width = vint(at + id_width)
    body = at + id_width + width
    mask = (1 << (7 * width)) - 1
    size = raw & mask
    end = None if size == mask else body + size
    assert end is None or end <= limit
    return tag, body, end


def cluster_sizes(data, seekable):
    tag, _, pos = element(data, 0, len(data))
    assert tag == 0x1a45dfa3 and pos is not None
    tag, pos, segment_end = element(data, pos, len(data))
    assert tag == SEGMENT and segment_end == (len(data) if seekable else None)
    sizes = []
    while pos < len(data):
        tag, body, end = element(data, pos, len(data))
        if tag != CLUSTER:
            assert end is not None
            pos = end
            continue
        assert (end is not None) == seekable
        pos = body
        limit = len(data) if end is None else end
        while pos < limit:
            child, _, next_pos = element(data, pos, limit)
            if child in LEVEL_ONE:
                assert end is None
                break
            assert next_pos is not None
            pos = next_pos
        sizes.append(pos - body)
    assert sizes and all(sizes)
    return sizes


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "probe", "report"):
        parser.add_argument("--" + name, type=Path, required=True)
    for name in ("file", "pipe"):
        parser.add_argument("--" + name, type=Path, action="append", default=[])
    opts = parser.parse_args()
    rows = {}
    for seekable, paths in ((True, opts.file), (False, opts.pipe)):
        for path in paths:
            data = path.read_bytes()
            sizes = cluster_sizes(data, seekable)
            stock = subprocess.run([opts.stock.with_name("ffprobe"), "-v", "error",
                                    "-show_entries", "packet=stream_index", "-of", "csv=p=0", path],
                                   capture_output=True, check=True)
            assert not stock.stderr, stock.stderr
            row = compare(opts.probe, opts.stock, path)
            rows[str(path)] = {**row, "bytes": len(data), "cluster_payloads": sizes}
    assert rows
    opts.report.write_text(json.dumps(rows, indent=2) + "\n")
    print(f"{len(rows)} outputs, {sum(row['packets'] for row in rows.values())} packets")


if __name__ == "__main__":
    main()
