"""Compare retained libavcodec packets for signed frame strides and decode them with CharLS."""
from pathlib import Path
import argparse
import json
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from mjpeg.jpegls_state.media import encoder_rows, reference
from upstream.avclient import client_link


def client(build, output):
    cmd = client_link(build)
    cmd[cmd.index("ffprobe_g")] = str(output)
    cmd[1:1] = ["-I.", "-Isrc", str(HERE / "frames.c")]
    subprocess.run(cmd, cwd=build, check=True)
    return output


def image(fmt, width, height, frame):
    channels = 3 if fmt in ("rgb24", "bgr24") else 1
    mask = 65535 if fmt == "gray16le" else 255
    words = []
    for y in range(height):
        for x in range(width):
            for c in range(channels):
                value = (c * 97 + y) if frame == 0 else (x * 43 - y * 23 + c * 101)
                if frame == 2:
                    value = (x // 120 + c) * 7 if (x + y) % 43 else mask
                words.append(value & mask)
    raw = struct.pack("<" + "H" * len(words), *words) if fmt == "gray16le" else bytes(words)
    if fmt == "bgr24":
        words = [v for i in range(0, len(words), 3) for v in reversed(words[i:i+3])]
    return raw, words


def grade(stock, selected, charls, decoder, output):
    output.mkdir(parents=True, exist_ok=True)
    clients = [client(build, output / ("frames-" + name))
               for build, name in ((stock, "stock"), (selected, "vive"))]
    originals = encoder_rows((stock / "ffmpeg", selected / "ffmpeg"), charls, decoder, output)
    packets = recovered = 0
    for fmt in ("gray", "gray16le", "rgb24", "bgr24"):
        frames = [image(fmt, 257, 7, n) for n in range(3)]
        raw = b"".join(data for data, _ in frames)
        for near in range(3):
            for reject in (-1, 1):
                products = [subprocess.check_output([exe, fmt, "257", "7", str(near), stride, str(reject)], input=raw)
                            for exe in clients for stride in ("0", "1")]
                wire = products[0]
                assert all(product == wire for product in products), (fmt, near, reject)
                offset = 0
                for n, (_, expected) in enumerate(frames):
                    if n == reject:
                        continue
                    pts, flags, size = struct.unpack_from("<qII", wire, offset)
                    assert pts == n and flags & 1
                    offset += 16
                    path = output / "frame.jls"
                    path.write_bytes(wire[offset:offset+size])
                    offset += size
                    info, error, data = reference(decoder, path)
                    assert info and info["near"] == near, (fmt, near, error)
                    values = struct.unpack("<" + "H" * (len(data)//2), data) if fmt == "gray16le" else data
                    assert len(values) == len(expected)
                    assert max(abs(a-b) for a, b in zip(values, expected)) <= near
                    if reject < 0:
                        packets += 1
                    else:
                        recovered += 1
                assert offset == len(wire)
    return {"original_images": len(originals), "retained_packets": packets,
            "packets_in_refusal_sequences": recovered, "signed_strides": [-1, 1]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "charls", "reference", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    a = parser.parse_args()
    result = grade(a.stock.resolve(), a.vive.resolve(), a.charls.resolve(),
                   a.reference.resolve(), a.work.resolve())
    (a.work / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result)
