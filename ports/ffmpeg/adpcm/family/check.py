"""Compare FFmpeg's registered ADPCM family with stock through libavcodec."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ADPCM = HERE.parent
sys.path.insert(0, str(ADPCM.parent))
from upstream.avclient import client_link
from adpcm.family.build import DECODERS


def packet_transcript(group, build, out, cc, arguments=()):
    out.mkdir(parents=True, exist_ok=True)
    command = client_link(build)
    command[0] = cc
    command[command.index("ffprobe_g")] = str(out / "packets")
    command[1:1] = ["-I", build, "-I", build / "src", ADPCM / group / "packets.c"]
    subprocess.run(command, cwd=build, check=True)
    transcript = out / "packets.bin"
    with transcript.open("wb") as stream:
        subprocess.run([out / "packets", *arguments], stdout=stream, check=True)
    return transcript.read_bytes()


def qualify(build, out, cc):
    out.mkdir(parents=True, exist_ok=True)
    report = {}
    lifecycle = sorted(codec.lower() for codec in (*DECODERS, "ADPCM_AICA", "ADPCM_YAMAHA"))
    for group, args in (("console", ()), ("ea", ()), ("game", ()), ("family", lifecycle)):
        transcripts = [packet_transcript(group, build / arm, out / group / arm, cc, args)
                       for arm in ("stock", "vive")]
        if not transcripts[0] or transcripts[0] != transcripts[1]:
            raise ValueError(f"{group} decoder packet traces differ")
        report[group] = {"transcript_bytes": len(transcripts[0])}
    for group in ("ima_blocks", "ima_game", "voice", "sanyo", "encoders"):
        target = out / group
        args = (["--build", build] if group in ("voice", "sanyo") else
                ["--stock", build / "stock", "--vive", build / "vive"])
        subprocess.run([sys.executable, ADPCM / group / "check.py", *args, "--out", target],
                       env=os.environ | {"CC": cc}, check=True)
        report[group] = "passed"
    return report


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--build", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--cc", default=os.environ.get("CC", "clang"))
    args = p.parse_args()
    result = qualify(args.build.resolve(), args.out.resolve(), args.cc)
    (args.out / "results.json").write_text(json.dumps(result, indent=2) + "\n")
