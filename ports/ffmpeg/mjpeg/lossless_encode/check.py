"""Compare registered lossless JPEG packets, reconstruction, signed planes and refusal paths."""
import argparse
import json
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


FORMATS = ("bgr24", "bgra", "bgr0", "yuvj420p", "yuv420p", "yuvj422p", "yuv422p", "yuvj444p", "yuv444p")


def client(build, exe):
    cmd = client_link(build)
    cmd[cmd.index("ffprobe_g")] = str(exe)
    cmd[1:1] = ["-I.", "-Isrc", str(HERE / "frames.c")]
    subprocess.run(cmd, cwd=build, check=True)
    return exe


def read(exe, fmt, pred, flip=0, tight=0, strict=0, full=1, icc=0):
    output = subprocess.check_output([exe, fmt, "15", "7", str(pred), str(flip),
                                      str(tight), str(strict), str(full), str(icc)])
    opened, = struct.unpack_from("<i", output)
    if opened < 0:
        assert len(output) == 4
        return opened, []
    drain, eof = struct.unpack_from("<ii", output, 4)
    assert drain == 0 and eof == -541478725
    offset, packets = 12, []
    for n in range(3):
        rc, = struct.unpack_from("<i", output, offset)
        offset += 4
        if rc < 0:
            packets.append((rc, b""))
            continue
        pts, dts, flags, size = struct.unpack_from("<iiii", output, offset)
        offset += 16
        assert pts == dts == 101 + n*7 and flags & 1
        packet = output[offset:offset+size]
        assert packet.startswith(b"\xff\xd8") and packet.endswith(b"\xff\xd9")
        packets.append((0, packet))
        offset += size
    assert offset == len(output)
    return opened, packets


def expected_pixels(fmt, n):
    def byte(c, x, y):
        return (23 + c*47 + 7*x + 113*y + 37*n + (x*y if n == 2 else 0)) & 255
    if fmt.startswith("bgr"):
        step = 3 if fmt == "bgr24" else 4
        channels = 4 if fmt == "bgra" else 3
        pixels = bytes(byte(0, x*step+c, y) for y in range(7) for x in range(15) for c in range(channels))
        return "bgra" if channels == 4 else "bgr24", pixels
    sx = 1 if "444" in fmt else 2
    sy = 2 if "420" in fmt else 1
    pixels = bytes(byte(c, x, y) for c in range(3)
                   for y in range(7 if c == 0 else (7+sy-1)//sy)
                   for x in range(15 if c == 0 else (15+sx-1)//sx))
    return "yuvj" + fmt[-4:], pixels


def reconstruct(stock, fmt, n, packet):
    pixel_format, expected = expected_pixels(fmt, n)
    cmd = [stock, "-nostdin", "-v", "error", "-f", "image2pipe", "-c:v", "mjpeg", "-i", "pipe:0",
           "-frames:v", "1", "-threads", "1", "-pix_fmt", pixel_format, "-c:v", "rawvideo",
           "-f", "rawvideo", "pipe:1"]
    actual = subprocess.check_output(cmd, input=packet)
    assert actual == expected, (fmt, n, len(actual), len(expected))


def check_icc(jpeg, size):
    chunks, at = [], 2
    while at + 4 <= len(jpeg) and jpeg[at:at+2] != b"\xff\xda":
        length = int.from_bytes(jpeg[at+2:at+4], "big")
        assert length >= 2
        payload = jpeg[at+4:at+2+length]
        if jpeg[at:at+2] == b"\xff\xe2" and payload.startswith(b"ICC_PROFILE\0"):
            chunks.append(payload[12:])
        at += length + 2
    assert len(chunks) == 2
    assert all(part[:2] == bytes([i+1, len(chunks)]) for i, part in enumerate(chunks))
    assert b"".join(part[2:] for part in chunks) == bytes((i*13+33)&255 for i in range(size))


def threaded(stock, selected):
    sequences = 0
    for fmt in ("bgra", "yuvj420p", "yuvj444p"):
        data = b"".join(expected_pixels(fmt, n)[1] for n in range(9))
        for predictor in (1, 2, 3):
            products = []
            for binary in (stock, selected):
                for threads in (1, 4):
                    cmd = [binary / "ffmpeg", "-nostdin", "-v", "error", "-f", "rawvideo",
                           "-s", "15x7", "-pix_fmt", fmt, "-color_range", "pc", "-i", "pipe:0",
                           "-c:v", "ljpeg", "-threads:v", str(threads), "-pred", str(predictor),
                           "-color_range", "pc", "-f", "image2pipe", "pipe:1"]
                    products.append(subprocess.check_output(cmd, input=data))
            assert products[0] and all(p == products[0] for p in products), (fmt, predictor)
            sequences += 1
    return sequences


def grade(stock, selected, work):
    work.mkdir(parents=True, exist_ok=True)
    baseline, candidate = [client(build, work / name) for build, name in ((stock,"stock"), (selected,"vive"))]
    good, pixel_checks, tight_checks = 0, 0, 0
    for fmt in FORMATS:
        for pred in (1, 2, 3):
            ref = read(baseline, fmt, pred, icc=65541)
            assert ref == read(candidate, fmt, pred, icc=65541)
            assert ref == read(baseline, fmt, pred, flip=1, icc=65541)
            assert ref == read(candidate, fmt, pred, flip=1, icc=65541)
            assert ref[0] == 0 and all(rc == 0 for rc, _ in ref[1])
            check_icc(ref[1][1][1], 65541)
            good += len(ref[1])
            for n, (_, packet) in enumerate(ref[1]):
                reconstruct(stock / "ffmpeg", fmt, n, packet)
                pixel_checks += 1
    for fmt in ("yuvj420p", "yuvj422p", "yuvj444p"):
        for flip in (0, 1):
            rc, packets = read(candidate, fmt, 3, tight=1, flip=flip)
            assert rc == 0
            for n, (status, packet) in enumerate(packets):
                assert status == 0
                reconstruct(stock / "ffmpeg", fmt, n, packet)
                tight_checks += 1
    assert read(baseline, "yuv420p", 2, full=0) == read(candidate, "yuv420p", 2, full=0) == (-22, [])
    assert read(baseline, "yuv420p", 2, strict=-1, full=0) == read(candidate, "yuv420p", 2, strict=-1, full=0)
    rejected = read(baseline, "bgr24", 1, icc=16_777_216)
    assert rejected == read(candidate, "bgr24", 1, icc=16_777_216)
    assert [rc for rc, _ in rejected[1]] == [0, -1094995529, 0]
    return {"formats": len(FORMATS), "predictors": 3, "retained_packets": good,
            "reconstructed_images": pixel_checks, "guarded_reconstructions": tight_checks,
            "threaded_sequences": threaded(stock, selected),
            "icc_refusal_recovered": True}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "vive", "work"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    result = grade(args.stock.resolve(), args.vive.resolve(), args.work.resolve())
    (args.work / "summary.json").write_text(json.dumps(result, indent=2) + "\n")
    print(result)
