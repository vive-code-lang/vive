"""Send the same predictive MPEG-1/2 packets, including damaged slices, through both decoders."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check import source
from driver import compare


def fixture(stock, directory, codec):
    raw = directory / "input.yuv"
    raw.write_bytes(source(64, 48, 2))
    path = directory / (codec + ".es")
    subprocess.run([stock / "ffmpeg", "-v", "error", "-f", "rawvideo", "-pix_fmt", "yuv420p",
                    "-s", "64x48", "-r", "25", "-i", raw, "-frames:v", "6", "-c:v", codec,
                    "-threads", "1", "-flags", "+bitexact", "-bf", "2", "-g", "6", "-q:v", "6",
                    "-f", codec, path], check=True)
    data = path.read_bytes()
    packets = json.loads(subprocess.check_output([stock / "ffprobe", "-v", "error", "-show_packets",
                                                  "-show_entries", "packet=pos,size", "-of", "json", path]))["packets"]
    dest = directory / (codec + ".packets")
    with dest.open("wb") as f:
        for packet in packets:
            pos, size = int(packet["pos"]), int(packet["size"])
            f.write(struct.pack("<I", size))
            f.write(data[pos:pos + size])
    return dest


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        files = [fixture(args.stock, Path(temp), name) for name in ("mpeg1video", "mpeg2video")]
        count = compare(HERE / "packet_check.c", args.stock, args.candidate, files)
        print(f"{count} native packet-history bytes matched")
