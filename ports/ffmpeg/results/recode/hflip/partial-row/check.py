"""Replay a real checked short-row refusal inside the filtered decoder fixture."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PORT = HERE.parents[3]
sys.path.insert(0, str(PORT))
from recode.parallel_check import build_native_probe


def run(app, libraries, host, source, pixels, sanitize, cc):
    with TemporaryDirectory(prefix="vive-hflip-refusal-") as tmp:
        work = Path(tmp)
        for obj in app.parent.glob("*.o"):
            if obj.name != "hflip_row.o":
                (work / obj.name).symlink_to(obj)
        flags = ["-std=c11", "-O3", "-fPIC", "-I", host.parents[1] / "core/runtime"]
        if sanitize:
            flags += ["-fsanitize=address,undefined", "-fno-sanitize-recover=all", "-fno-omit-frame-pointer"]
        subprocess.run([cc, *flags, "-Dvive_hflip_row=checked_row", "-c", app.parent / "hflip_row.c",
                        "-o", work / "hflip_row.o"], check=True)
        exe = work / "probe"
        build_native_probe(libraries, host, work / "vive-ffmpeg", sanitize, HERE / "check.c", exe, cc)
        result = subprocess.run([exe, source, pixels], capture_output=True, text=True, check=True)
        return dict(outcomes=[json.loads(line) for line in result.stdout.splitlines()], stderr=result.stderr)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--diagnostic", type=Path, required=True)
    parser.add_argument("--diagnostic-sanitized", type=Path, required=True)
    parser.add_argument("--ffmpeg-build", type=Path, required=True)
    parser.add_argument("--host-source", type=Path, default=PORT)
    parser.add_argument("--source", type=Path, required=True, help="29-picture compressed input")
    parser.add_argument("--pixels", type=Path, required=True, help="independently decoded YUV420P input")
    parser.add_argument("--cc", default="cc")
    args = parser.parse_args()
    rows = {name: run(app.resolve(), args.ffmpeg_build.resolve(), args.host_source.resolve(),
                      args.source.resolve(), args.pixels.resolve(), sanitize, args.cc)
            for name, app, sanitize in (("diagnostic", args.diagnostic, False),
                                        ("diagnostic-sanitized", args.diagnostic_sanitized, True))}
    print(json.dumps(rows, indent=2))
