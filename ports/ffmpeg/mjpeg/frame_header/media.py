"""Compare changing frame headers and malformed SOF packets on the registered commands."""
import argparse
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mjpeg.mjpeg_tables.products import run, worker_logs


def mixed_sequence(stock, vive, inputs):
    data = b"".join(p.read_bytes() for p in inputs)
    args = ["-v", "error", "-f", "mjpeg", "-select_streams", "v:0", "-show_frames",
            "-show_entries", "frame=width,height,pix_fmt,pict_type,color_range", "-of", "json", "pipe:0"]
    before, after = (run([b/"ffprobe", *args], data) for b in (stock, vive))
    assert before == after and before[0] == 0
    frames = json.loads(after[1])["frames"]
    assert len(frames) == len(inputs)
    return frames


def malformed(stock, vive, files):
    selected = {}
    for path in files:
        packet = path.read_bytes()
        match = re.search(rb"\xff[\xc0-\xc3\xf7]", packet)
        if match and match.end()+7 < len(packet):
            start = match.end()
            kind = packet[start-1], packet[start+2], packet[start+7]
            selected.setdefault(kind, (path, packet, start))
    rows = []
    for kind, (path, packet, start) in selected.items():
        for offset, value in [(0,127),(1,5),(2,0),(2,17),(3,0),(4,0),(7,0),(7,5),(9,0),(9,65),(10,4)]:
            blob = bytearray(packet)
            blob[start+offset] = value
            decoder = "jpegls" if kind[0] == 0xf7 else "mjpeg"
            args = ["-nostdin", "-v", "error", "-threads", "1", "-f", "image2pipe", "-c:v", decoder,
                    "-i", "pipe:0", "-frames:v", "1", "-threads", "1", "-c:v", "rawvideo",
                    "-f", "rawvideo", "pipe:1"]
            before, after = (run([b/"ffmpeg", *args], blob) for b in (stock, vive))
            assert before[:2] == after[:2] and worker_logs(before[2]) == worker_logs(after[2]), (path, offset, value)
            rows.append(dict(file=path.name, offset=offset, value=value, status=after[0], size=len(after[1])))
    return rows


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "report"):
        p.add_argument("--"+name, type=Path, required=True)
    for name in ("sequence", "files"):
        p.add_argument("--"+name, type=Path, nargs="+", required=True)
    a = p.parse_args()
    seq = mixed_sequence(a.stock, a.vive, a.sequence)
    damaged = malformed(a.stock, a.vive, a.files)
    a.report.write_text(json.dumps(dict(sequence=seq, damaged=damaged), indent=2) + "\n")
    print(len(seq), "consecutive frames,", len(damaged), "modified headers")
