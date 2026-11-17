"""Compare -benchmark_all operation labels and media with the real FFmpeg command."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import subprocess


def run(exe, enabled):
    frame = bytes(range(128)) * 2
    options = ["-benchmark", "-benchmark_all"] if enabled else []
    args = ["-nostdin", "-nostats", "-hide_banner", "-loglevel", "repeat+info", *options,
            "-f", "rawvideo", "-pix_fmt", "gray", "-s", "16x16", "-r", "12", "-i", "pipe:0",
            "-threads:v", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
    result = subprocess.run([exe, *args], input=frame*9, capture_output=True)
    if result.returncode or result.stdout != frame*9:
        raise RuntimeError((exe, result.returncode, result.stderr))
    phases = re.findall(rb"bench:\s+\d+ user\s+\d+ sys\s+\d+ real (.*?)\s*\n", result.stderr)
    total = re.search(rb"bench: utime=.*? stime=.*? rtime=", result.stderr) is not None
    rss = re.search(rb"bench: maxrss=\d+KiB", result.stderr) is not None
    if enabled != bool(phases) or enabled != total or enabled != rss:
        raise AssertionError((options, result.stderr))
    return Counter(phase.decode() for phase in phases)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    records = {}
    for enabled in (False, True):
        first = run(args.stock, enabled)
        second = run(args.candidate, enabled)
        if first != second:
            raise AssertionError((first, second))
        records["on" if enabled else "off"] = first
    print(json.dumps(records, indent=2))
