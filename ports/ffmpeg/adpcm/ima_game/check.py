"""Compare registered IMA game decoders in two configured FFmpeg 8.1.1 builds."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link


def compare(stock, vive, out, cc, codecs, extra_vive=()):
    out.mkdir(parents=True, exist_ok=True)
    traces = {}
    for arm, build, extra in (("stock", stock, ()), ("vive", vive, extra_vive)):
        dest = out / arm
        dest.mkdir(exist_ok=True)
        client = dest / "packets"
        command = client_link(build)
        command[0] = cc
        command[command.index("ffprobe_g")] = str(client)
        command[1:1] = ["-I", build, "-I", build / "src", HERE / "packets.c", *extra]
        subprocess.run(command, cwd=build, check=True)
        for codec in codecs:
            run = subprocess.run([client, codec], capture_output=True, check=True)
            if not run.stdout:
                raise ValueError(f"{codec} produced an empty transcript")
            logs = re.sub(rb" @ 0x[0-9a-fA-F]+", b"", run.stderr)
            for suffix, data in ((".bin", run.stdout), (".log", logs)):
                filename = codec + suffix
                (dest / filename).write_bytes(data)
                if arm == "vive" and data != (out / "stock" / filename).read_bytes():
                    raise ValueError(f"{filename} differs from stock")
            traces[codec] = len(run.stdout)
    result = {"codecs": len(traces), "packet_submissions": len(traces) * 4 * 16,
              "transcript_bytes": traces}
    (out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


if __name__ == "__main__":
    from adpcm.ima_game.provider import DECODERS

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True)
    parser.add_argument("--vive", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--cc", default=os.environ.get("CC", "clang"))
    names = tuple(codec.lower() for codec in DECODERS)
    parser.add_argument("--codec", action="append", choices=names)
    args = parser.parse_args()
    print(json.dumps(compare(args.stock.resolve(), args.vive.resolve(), args.out.resolve(), args.cc,
                             args.codec or names), indent=2))
