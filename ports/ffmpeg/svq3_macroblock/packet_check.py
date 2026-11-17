"""Decode constructed SVQ3 macroblocks inside a real QuickTime video packet."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile


def ue(value):
    """Interleaved unsigned Exp-Golomb code."""
    return "".join("0" + bit for bit in bin(value + 1)[3:]) + "1"


def mb(raw, codes):
    return ue(raw - 8) + "".join(ue(code) for code in codes)


def packets(count):
    # A first coefficient at scan position 15 succeeds. The next write exceeds
    # the block. Chroma DC has a four-position scan and uses a different escape.
    overflow = (61, 1, 0)
    return (
        ("DC-128", mb(33, (3,)) * count, None),
        ("paired intra4", mb(8, (0,) * 8 + (3,)) * count, None),
        ("intra16 DC", mb(9, (0, 0)) * count, None),
        ("intra16 nonzero DC", mb(9, (0, 1, 0)) * count, None),
        ("luma DC overflow", mb(9, (0, *overflow)), "error while decoding intra luma dc"),
        ("chroma DC overflow", mb(13, (0, 0, 29, 1, 0)), "error while decoding chroma dc block"),
        ("chroma AC overflow", mb(17, (0, 0, 0, 0, *overflow)), "error while decoding chroma ac block"),
        ("luma AC overflow", mb(8, (0,) * 8 + (0, *overflow)), "error while decoding block"),
        ("invalid coded pattern", mb(33, (48,)), "cbp_vlc=48"),
        ("quantizer outside range", mb(9, (57,)), "qscale:45"),
    )


def slice_packet(blocks):
    # I slice, unencrypted, picture 0, quantizer 16, no optional header data.
    bits = ue(2) + "0" + "00000000" + "10000" + "000000" + blocks + "0000000000000000"
    bits += "0" * (-len(bits) % 8)
    payload = int(bits, 2).to_bytes(len(bits) // 8, "big")
    # The two-byte length form places the first payload byte at the end.
    return b"\x41" + len(payload).to_bytes(2, "big") + payload[1:] + payload[:1]


def decode(binary, path):
    run = subprocess.run([binary, "-v", "error", "-xerror", "-threads", "1", "-i", path,
                          "-map", "0:v:0", "-an", "-frames:v", "1", "-fps_mode", "passthrough",
                          "-f", "framemd5", "-"], capture_output=True)
    # FFmpeg's logging prefixes contain process-local context addresses.
    diagnostics = re.sub(rb"(?<= @ )0x[\da-fA-F]+", b"0xADDR", run.stderr)
    return run.returncode, run.stdout, diagnostics


def check(stock, checked, sample):
    info = json.loads(subprocess.check_output([stock / "ffprobe", "-v", "error", "-select_streams", "v:0",
                      "-show_entries", "stream=width,height:packet=pos,size", "-read_intervals", "%+#1",
                      "-of", "json", sample]))
    frame = info["streams"][0]
    count = ((frame["width"] + 15) // 16) * ((frame["height"] + 15) // 16)
    packet = info["packets"][0]
    start, capacity = int(packet["pos"]), int(packet["size"])
    movie = bytearray(sample.read_bytes())
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "macroblock.mov"
        for label, blocks, error in packets(count):
            payload = slice_packet(blocks)
            if len(payload) > capacity:
                raise ValueError(f"{label} does not fit the original packet")
            movie[start:start + capacity] = payload.ljust(capacity, b"\0")
            path.write_bytes(movie)
            expected = decode(stock / "ffmpeg", path)
            actual = decode(checked / "ffmpeg", path)
            status, frames, log = expected
            n = sum(row[:1].isdigit() for row in frames.splitlines())
            if actual != expected:
                raise ValueError(f"{label}: packet status, decoded output or diagnostics differ")
            if error is None:
                if status or n != 1:
                    raise ValueError(f"{label}: the original decoder did not output the frame")
            elif status == 0 or n or error.encode() not in log:
                raise ValueError(f"{label}: expected the original decoder to report {error!r}")
    print("4 constructed intra frames and 6 malformed coefficient/header packets matched stock")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("checked", type=Path)
    p.add_argument("samples", type=Path)
    a = p.parse_args()
    check(a.stock.resolve(), a.checked.resolve(), a.samples / "svq3/Vertical400kbit.sorenson3.mov")
