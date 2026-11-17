"""Compare VVC decoder SEI state, decoded frame metadata and pixels with FFmpeg 8.1.1."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h26x.hevc_sei.check import escaped


def probe(build):
    subprocess.run(["make", "-f", "Makefile", "-f", HERE / "probe.mk", "vvc-sei-probe"],
                   cwd=build, check=True, stdout=subprocess.DEVNULL)
    return subprocess.run([build / "vvc-sei-probe"], capture_output=True, check=True)


def direct(stock, candidate):
    with ThreadPoolExecutor() as pool:
        a, b = pool.map(probe, (stock, candidate))
    if a.stderr != b.stderr:
        raise AssertionError("VVC SEI diagnostics, return status or state size differs")
    if len(a.stdout) != len(b.stdout):
        raise AssertionError(f"VVC SEI state size differs: {len(a.stdout)} and {len(b.stdout)}")
    if a.stdout != b.stdout:
        first = next(i for i, (x, y) in enumerate(zip(a.stdout, b.stdout, strict=True)) if x != y)
        states = [(int(n), int(at)) for n, at in re.findall(rb"event (\d+) at (\d+)", a.stderr)]
        n, start = next((n, at) for n, at in reversed(states) if at <= first)
        raise AssertionError(f"VVC SEI state differs in record {n}, byte {first - start}")
    statuses = [int(s) for s in re.findall(rb"status (-?\d+)", a.stderr)]
    if set(statuses) != {0, 1, -12, -1094995529}:
        raise AssertionError(f"VVC SEI fixture missed a control-flow path: {set(statuses)}")
    diagnostics = sum(line.startswith(b"log ") for line in a.stderr.splitlines())
    return {"calls": len(statuses), "state_bytes_compared": len(a.stdout),
            "diagnostics": diagnostics, "statuses": sorted(set(statuses))}


def with_metadata(stream):
    # Prefix orientation, mastering display, content light and viewing environment
    # records in front of the first coded picture, using normative VVC CBS layouts.
    messages = ((47, bytes([0x58])),
                (137, struct.pack(">8H2I", 18000, 16000, 8500, 39850, 6550, 2300,
                                  15635, 16450, 10000000, 13)),
                (144, struct.pack(">2H", 1234, 432)),
                (148, struct.pack(">I2H", 250000, 15000, 16000)))
    rbsp = b"".join(bytes([kind, len(body)]) + body for kind, body in messages) + b"\x80"
    for prefix in re.finditer(rb"\x00\x00(?:\x00)?\x01(..)", stream, re.DOTALL):
        if (prefix[1][1] >> 3) < 12:
            return stream[:prefix.start()] + b"\0\0\1\0\xb9" + escaped(rbsp) + stream[prefix.start():]
    raise ValueError("VVC fixture has no coded picture")


def decoded(build, stream):
    cmd = ["-v", "error", "-threads", "1", "-f", "vvc", "-i", "pipe:0"]
    frames = subprocess.check_output([build / "ffprobe", *cmd, "-show_frames", "-of", "json"], input=stream)
    pixels = subprocess.check_output([build / "ffmpeg", *cmd, "-bitexact", "-c:v", "rawvideo",
                                      "-f", "framecrc", "pipe:1"], input=stream)
    return json.loads(frames)["frames"], pixels


def media(stock, candidate, file):
    rows = []
    source = file.read_bytes()
    for name, stream in (("original", source), ("injected", with_metadata(source))):
        a, b = (decoded(build, stream) for build in (stock, candidate))
        if a != b:
            raise AssertionError(f"{file.name} {name}: decoded metadata or frame checksum differs")
        types = {d["side_data_type"] for f in a[0] for d in f.get("side_data_list", ())}
        if name == "injected":
            for cue in ("3x3 displaymatrix", "Mastering display metadata", "Content light level metadata",
                        "Ambient viewing environment"):
                if cue not in types:
                    raise AssertionError(f"{file.name}: stock did not export injected {cue}: {types}")
            light = next(d for f in a[0] for d in f.get("side_data_list", ()) if "max_content" in d)
            if (light["max_content"], light["max_average"]) != (1234, 432):
                raise AssertionError(f"{file.name}: wrong content-light side data {light}")
        rows.append({"case": name, "frames": len(a[0]), "side_data": sorted(types)})
    return rows


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stock", type=Path)
    p.add_argument("candidate", type=Path)
    p.add_argument("--vvc", type=Path, action="append", default=[])
    p.add_argument("--report", type=Path)
    a = p.parse_args()
    stock, candidate = a.stock.resolve(), a.candidate.resolve()
    result = {"direct": direct(stock, candidate),
              "vvc": {f.name: media(stock, candidate, f) for f in a.vvc}}
    text = json.dumps(result, indent=2) + "\n"
    if a.report:
        a.report.write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
