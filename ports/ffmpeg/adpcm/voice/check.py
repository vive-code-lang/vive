"""Compare public libavcodec output records for the seven voice ADPCM decoders."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def qualify(build, out, cc):
    names = ("adpcm_ms", "adpcm_ct", "adpcm_sbpro_2", "adpcm_sbpro_3",
             "adpcm_sbpro_4", "adpcm_swf", "adpcm_zork")
    out.mkdir(parents=True, exist_ok=True)
    sizes = {}
    for arm in ("stock", "vive"):
        target = build / arm
        program = out / ("packets-" + arm)
        cmd = client_link(target)
        cmd[0] = cc
        cmd[cmd.index("ffprobe_g")] = str(program)
        cmd[1:1] = ["-I", target, "-I", build / ("src-" + arm), HERE / "packets.c"]
        subprocess.run(cmd, cwd=target, check=True)
        for name in names:
            records = subprocess.check_output([program, name])
            path = out / (name + "-" + arm + ".bin")
            path.write_bytes(records)
            if arm == "vive" and records != (out / (name + "-stock.bin")).read_bytes():
                raise ValueError(f"{name} packet records differ")
            sizes[name] = len(records)
    return sizes


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cc", default="clang")
    args = parser.parse_args()
    sizes = qualify(args.build.resolve(), args.out.resolve(), args.cc)
    print(json.dumps(sizes, indent=2))
