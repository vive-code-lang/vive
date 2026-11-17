"""Exercise film-grain selection in an HEVC decoding session using an upstream FATE stream."""
import argparse
import json
from pathlib import Path
import re
import subprocess


def grain_message():
    # H.274 additive model, luma only, one interval [0,255] and amplitude 40.
    fields = "0" + "00" + "0" + "00" + "0100" + "100" + "00000000" + "000"
    fields += "00000000" + "11111111" + "0000001010000" + "1"
    # Complete the SEI payload with its alignment marker.
    fields += "1"
    fields += "0" * (-len(fields) % 8)
    body = int(fields, 2).to_bytes(len(fields) // 8, "big")
    rbsp = bytes((19, len(body))) + body + b"\x80"
    escaped = bytearray()
    for octet in rbsp:
        if escaped.endswith(b"\0\0") and octet < 4:
            escaped.append(3)
        escaped.append(octet)
    return b"\0\0\1\x4e\x01" + escaped


def check(stock, vive, sample):
    stream = sample.read_bytes()
    start = next(m.start() for m in re.finditer(b"\x00\x00(?:\x00)?\x01(.)", stream, re.DOTALL)
                 if (m[1][0] >> 1) & 63 < 32)
    stream = stream[:start] + grain_message() + stream[start:]
    def pair(tool, flags, args):
        values = [subprocess.check_output([p / tool, "-v", "error", "-threads", "1", *flags, "-f", "hevc",
                                            "-i", "pipe:0", *args], input=stream) for p in (stock, vive)]
        if values[0] != values[1]:
            raise AssertionError(f"registered {tool} differs with {flags}")
        return values[0]
    draw = ["-c:v", "rawvideo", "-bitexact", "-f", "framecrc", "pipe:1"]
    export = ["-export_side_data", "+film_grain"]
    pixels = pair("ffmpeg", [], draw)
    clean = pair("ffmpeg", export, draw)
    applied = [row for row in pixels.splitlines() if row.startswith(b"0,")]
    exported = [row for row in clean.splitlines() if row.startswith(b"0,")]
    changed = sum(a != b for a, b in zip(applied, exported, strict=True))
    if not changed:
        raise AssertionError("no pixels changed when the software decoder applied film grain")
    info = json.loads(pair("ffprobe", export, ["-show_frames", "-of", "json"]))
    grain = sum(any(d["side_data_type"] == "Film grain parameters" for d in f.get("side_data_list", []))
                for f in info["frames"])
    if not grain:
        raise AssertionError("no exported grain parameters on decoded frames")
    return {"frames": len(applied), "grain_applied": changed, "grain_exported": grain}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("vive", type=Path)
    p.add_argument("sample", type=Path)
    a = p.parse_args()
    print(json.dumps(check(a.stock.resolve(), a.vive.resolve(), a.sample)))
