"""Compare the two registered ADPCM decoders with FFmpeg 8.1.1."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from upstream.avclient import client_link


def containers(channels):
    rate, blocks, align = 22050, 7, 128
    wave, aica = bytearray(), bytearray()
    for block in range(blocks):
        lanes = [[(i * 11 + (i >> 3) + ch * (3 + i * 7) + block) & 15
                  for i in range(2 * align)] for ch in range(channels)]
        def packed(nibbles):
            return bytes(lo | hi << 4 for lo, hi in zip(nibbles[::2], nibbles[1::2]))
        for lane in lanes:
            aica.extend(packed(lane))
        wave.extend(packed([code for frame in zip(*lanes) for code in frame]))

    frames = 2 * align * blocks
    header = bytearray(0x800)
    struct.pack_into("<7I", header, 0, channels, rate, 4, align, 0, frames, 1)
    header[213:224] = b"Sega Stream"
    def chunk(tag, data):
        return tag + struct.pack("<I", len(data)) + data
    fmt = struct.pack("<HHIIHHH", 0x20, channels, rate, rate * channels // 2, channels, 4, 0)
    riff = b"WAVE" + chunk(b"fmt ", fmt) + chunk(b"fact", struct.pack("<I", frames)) + chunk(b"data", wave)
    return {"wav": chunk(b"RIFF", riff), "str": header + aica}, frames


def public_packets(build, dest, cc):
    cmd = client_link(build)
    cmd[cmd.index("ffprobe_g")] = str(dest / "packets")
    cmd[1:1] = ["-I", str(build), "-I", str(build.parent / ("src-" + build.name)),
                str(HERE / "packets.c")]
    cmd[0] = cc
    subprocess.run(cmd, cwd=build, check=True)
    return subprocess.check_output([dest / "packets"])


def qualify(build, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    products = {}
    fate = ["acodec-adpcm-yamaha", "acodec-adpcm-yamaha-trellis"]
    for arm in ("stock", "vive"):
        target, dest = build / arm, out / arm
        dest.mkdir(exist_ok=True)
        subprocess.run(["make", *("fate-" + name for name in fate)], cwd=target, check=True)
        for name in fate:
            receipt = (target / "tests/data/fate" / (name + ".rep")).read_text().strip()
            if receipt != name + ":0::":
                raise ValueError(receipt)
        outputs = {"packets.bin": public_packets(target, dest, cc)}
        for channels in (1, 2):
            streams, frames = containers(channels)
            for ext, data in streams.items():
                path = dest / f"{channels}ch.{ext}"
                path.write_bytes(data)
                for transport, argv, stdin in (("file", path, None), ("pipe", "pipe:0", data)):
                    argv = [target / "ffmpeg", "-v", "error", "-nostdin", "-i", argv,
                            "-map", "0:a:0", "-c:a", "pcm_s16le", "-f", "s16le", "pipe:1"]
                    pcm = subprocess.check_output(argv, input=stdin)
                    if len(pcm) != 2 * channels * frames:
                        raise ValueError(f"{path} decoded to {len(pcm)} bytes")
                    outputs[f"{channels}ch-{ext}-{transport}.pcm"] = pcm
                if outputs[f"{channels}ch-wav-file.pcm"] != outputs[f"{channels}ch-{ext}-pipe.pcm"]:
                    raise ValueError(f"{path} changed its channel order or predictor sequence")
        for name, data in outputs.items():
            (dest / name).write_bytes(data)
            if arm == "vive" and data != (out / "stock" / name).read_bytes():
                raise ValueError(f"registered decoder mismatch for {name}")
        products[arm] = {name: len(data) for name, data in outputs.items()}
    return {"decoders": ["adpcm_yamaha", "adpcm_aica"], "fate": fate, "bytes": products}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    args = parser.parse_args()
    result = qualify(args.build.resolve(), args.out.resolve(), args.cc)
    (args.out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
