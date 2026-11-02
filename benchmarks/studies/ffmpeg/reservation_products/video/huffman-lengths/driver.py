"""Create the historical four-frame pattern and registered encoder command."""
from pathlib import Path

from model import Job


def build(study, args):
    from .build import prepare
    prepare(study, args)


def pixels(path):
    width, height = 352, 288
    data = bytearray()
    for frame in range(4):
        for plane in range(3):
            for i in range(width * height):
                value = i * 89 + (i // 7) * 67 + (i ^ (i >> 2)) * (frame + 1) + plane * 193 + frame * 37
                data.extend((value & 65535).to_bytes(2, "little"))
    path.write_bytes(data)


def encode(exe, media, frames, muxer="framecrc"):
    return [str(exe), "-v", "error", "-nostdin", "-f", "rawvideo", "-pix_fmt", "yuv444p16le",
            "-s", "352x288", "-stream_loop", "-1", "-i", str(media), "-frames:v", str(frames),
            "-threads", "1", "-fflags", "+bitexact", "-flags", "+bitexact", "-c:v", "ffvhuff",
            "-pred", "plane", "-context", "1", "-f", muxer, "pipe:1"]


def jobs(study, products, work):
    media = work / "yuv444p16le-352.raw"
    pixels(media)
    result = []
    for origin in ("git", "official"):
        name = origin + "-observer-overhead"
        if name not in products.requested_jobs:
            continue
        executables = {arm: study.exe(products, origin + "-" + arm) for arm in ("whole", "sections")}
        result.append(Job(name, {arm: encode(exe, media, 12) for arm, exe in executables.items()},
                          Path.read_bytes, 12, "encoded frame",
                          qualification={arm: encode(exe, media, 12, "nut") for arm, exe in executables.items()}))
    return result
