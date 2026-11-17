"""Compare the shared video start-code APIs and actual packet/plane output."""
import argparse
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def observations(build):
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk",
                    "video-startcode-client"], cwd=build, check=True)
    return subprocess.check_output([build / "video-startcode-client"])


def check(stock, candidate, samples):
    original, checked = (observations(build) for build in (stock, candidate))
    if original != checked:
        size = min(len(original), len(checked))
        field = next((i for i in range(size) if original[i] != checked[i]), size)
        k = field // 6 * 6
        raise AssertionError((k // 6, original[k:k+6].hex(), checked[k:k+6].hex()))
    clips = {}
    for file in samples:
        row = {}
        for format, command in (("packets", ["ffprobe", "-select_streams", "v:0", "-show_entries",
                                                     "packet=pts,dts,pos,size,flags", "-of", "compact", "-i"]),
                                ("frames", ["ffmpeg", "-threads", "1", "-i"])):
            outputs = []
            for build in (stock, candidate):
                binary, *args = command
                args = [build / binary, "-v", "error", *args, "pipe:0"]
                if format == "frames":
                    args.extend(["-map", "0:v:0", "-frames:v", "10", "-f", "framecrc", "pipe:1"])
                outputs.append(subprocess.check_output(args, input=file.read_bytes()))
            if outputs[0] != outputs[1] or not outputs[0]:
                raise AssertionError((file, format))
            row[format] = sum(1 for line in outputs[0].splitlines() if not line.startswith(b"#"))
        clips[file.name] = row
    return {"states": len(checked) // 6, "clips": clips}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("samples", nargs="*", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    result = check(args.stock.resolve(), args.candidate.resolve(), args.samples)
    if args.report:
        args.report.write_text(json.dumps(result, indent=2) + "\n")
    print(f"{result['states']} offset/state observations, {len(result['clips'])} raw streams")
