"""Check H.264 reconstruction memory and complete decoded planes against stock."""
import argparse
import json
import re
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def check(stock, candidate, archive, streams, gray, damaged):
    stock, candidate, archive = stock.resolve(), candidate.resolve(), archive.resolve()
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE.parent / "service_check.mk", "avc-mb-memory",
                    "CHECK_OUT=avc-mb-memory", "CHECK_SOURCE=" + str(HERE / "memory_check.c"),
                    "CHECK_LIB=" + str(archive)], cwd=stock, check=True)
    subprocess.run([stock / "avc-mb-memory"], check=True)
    if gray:
        for build in (stock, candidate):
            if "#define CONFIG_GRAY 1" not in (build / "config.h").read_text().splitlines():
                raise ValueError(f"--gray requires {build} configured with --enable-gray")
    frames = {}
    for source in streams:
        data = source.read_bytes()
        for thread_count in (1, 4):
            for mode in (("color", "gray") if gray else ("color",)):
                args = ["-v", "error", "-threads", str(thread_count)]
                if mode == "gray":
                    args += ["-flags", "+gray"]
                args += ["-f", "h264", "-i", "pipe:0", "-map", "0:v:0", "-fps_mode", "passthrough",
                         "-f", "framecrc", "pipe:1"]
                a, b = (subprocess.run([build / "ffmpeg", *args], input=data, check=True, capture_output=True).stdout
                        for build in (stock, candidate))
                count = sum(line.startswith(b"0,") for line in a.splitlines())
                if not count or a != b:
                    raise ValueError(f"{source.name} differs at {thread_count} threads in {mode}")
                frames[f"{source.name}/{mode}/{thread_count}"] = count
    errors = {}
    for source in damaged:
        data = source.read_bytes()
        replies = []
        for build in (stock, candidate):
            result = subprocess.run([build / "ffmpeg", "-v", "error", "-xerror", "-threads", "1",
                                     "-f", "h264", "-i", "pipe:0", "-map", "0:v:0",
                                     "-fps_mode", "passthrough", "-threads", "1", "-f", "framecrc", "pipe:1"],
                                    input=data, capture_output=True)
            # FFmpeg includes the process-local AVCodecContext address in log prefixes.
            logs = re.sub(rb"(?<= @ )0x[0-9a-f]+", b"<context>", result.stderr)
            replies.append((result.returncode, result.stdout, logs))
        if replies[0] != replies[1] or not replies[0][0] or not replies[0][2]:
            raise ValueError(f"Malformed stream error differs or was not observed for {source.name}")
        errors[source.name] = replies[0][0]
    return {"frames": frames, "damaged_stream_exit": errors}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("archive", type=Path)
    p.add_argument("streams", nargs="*", type=Path)
    p.add_argument("--gray", action="store_true", help="compare grayscale output on two --enable-gray builds")
    p.add_argument("--damaged", type=Path, action="append", default=[], help="compare fail-fast diagnostics")
    args = p.parse_args()
    print(json.dumps(check(args.stock, args.candidate, args.archive, args.streams, args.gray, args.damaged), sort_keys=True))
