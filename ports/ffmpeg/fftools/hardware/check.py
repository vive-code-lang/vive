"""Compare hardware CLI listing, parsing, selection failures and software fallback."""
import argparse
import json
from pathlib import Path
import re
import subprocess


def check(stock, candidate):
    raw = bytes((i * 17) & 255 for i in range(16 * 16 * 3))
    video = ["-f", "rawvideo", "-pixel_format", "rgb24", "-video_size", "16x16", "-i", "pipe:0",
             "-frames:v", "1", "-threads", "1", "-c:v", "rawvideo", "-f", "rawvideo", "pipe:1"]
    cases = [
        ("list-accelerators", ["-hwaccels"], True),
        ("list-device-types", ["-init_hw_device", "list"], True),
        ("unknown-type", ["-init_hw_device", "not_a_device=example"], False),
        ("unknown-source", ["-init_hw_device", "cuda=target@missing"], False),
        ("bad-options", ["-init_hw_device", "cuda=target:memory,unpaired"], False),
        ("unnamed-comma", ["-init_hw_device", "cuda,key=value"], False),
        ("missing-filter-device", ["-filter_hw_device", "missing"], False),
        ("configured-device-failure", ["-init_hw_device", "cuda=target:device-that-does-not-exist"], False),
        ("software-fallback", ["-hwaccel", "auto", *video], True),
    ]
    results = []
    for name, args, success in cases:
        outputs = []
        for exe in (stock, candidate):
            run = subprocess.run([exe, "-nostdin", "-hide_banner", "-v", "error", *args], input=raw, capture_output=True)
            diagnostic = re.sub(rb"0x[0-9a-fA-F]+", b"ADDR", run.stderr)
            outputs.append((run.returncode, run.stdout, diagnostic))
        a, b = outputs
        if a != b or (a[0] == 0) != success:
            raise ValueError((name, a, b))
        if name == "software-fallback" and a[1] != raw:
            raise ValueError("fallback changed the frame")
        results.append(dict(case=name, exit_code=b[0], stdout_bytes=len(b[1]), stderr_bytes=len(b[2])))
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.stock.resolve(), args.candidate.resolve()), indent=2))
