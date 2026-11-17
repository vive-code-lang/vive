"""Compare registered frame data, packet status and allocation refusal for block IMA."""
import argparse
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link
from adpcm.ima_blocks.provider import DECODERS


def compare(stock, vive, out, cc, extra_vive=()):
    out.mkdir(parents=True, exist_ok=True)
    binaries = []
    for arm, build, extra in (("stock", stock, ()), ("vive", vive, extra_vive)):
        dest = out / arm
        dest.mkdir(exist_ok=True)
        binary = dest / "packets"
        cmd = client_link(build)
        cmd[0] = cc
        cmd[cmd.index("ffprobe_g")] = str(binary)
        cmd[1:1] = ["-I", str(build), "-I", str((build / "src").resolve()),
                    str(HERE / "packets.c"), *extra]
        subprocess.run(cmd, cwd=build, check=True)
        binaries.append(binary)
    rows = []
    for codec in DECODERS:
        name = codec.lower()
        channels = (1,) if name.endswith("_amv") else (1, 2)
        if name.endswith("_dat4"):
            channels = (1, 2, 3, 7, 14)
        bits = (2, 3, 4, 5) if name.endswith("_wav") else (4,)
        for ch in channels:
            for bit in bits:
                alignments = (0,)
                if name.endswith(("_wav", "_xbox")):
                    alignments = (0, (4 + 2 * (4, 12, 4, 20)[bit - 2]) * ch)
                elif name.endswith(("_dk3", "_dk4", "_rad")):
                    alignments = (0, 29 + 4 * ch)
                for align in alignments:
                    args = [name, str(ch), str(bit), str(align)]
                    filename = "-".join(args) + ".bin"
                    streams = []
                    for binary in binaries:
                        data = subprocess.check_output([binary, *args])
                        (binary.parent / filename).write_bytes(data)
                        streams.append(data)
                    if streams[0] != streams[1]:
                        pos = next((i for i, (a, b) in enumerate(zip(*streams)) if a != b),
                                   min(map(len, streams)))
                        raise ValueError(f"{filename} first differs at byte {pos}")
                    frames, refused = struct.unpack("<qq", streams[0][-16:])
                    rows.append(dict(codec=name, channels=ch, bits=bit, align=align,
                                     frames=frames, allocation_refusals=refused,
                                     transcript_bytes=len(streams[0])))
    result = {"configurations": len(rows), "frames": sum(row["frames"] for row in rows),
              "packet_calls": len(rows) * 16, "rows": rows}
    (out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--stock", type=Path, required=True)
    p.add_argument("--vive", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    a = p.parse_args()
    print(json.dumps({k: v for k, v in compare(a.stock.resolve(), a.vive.resolve(),
                                                a.out.resolve(), a.cc).items() if k != "rows"}))
