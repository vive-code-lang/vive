"""Compare decoded frames, stream damage and the output queue against FFmpeg 8.1.1."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def remove_reference(stream):
    """Drop a complete non-IRAP reference picture from an Annex B sequence."""
    starts = list(re.finditer(rb"\x00\x00(?:\x00)?\x01", stream))
    begin = None
    for match in starts:
        at = match.end()
        if at + 2 >= len(stream):
            break
        kind = stream[at] >> 1 & 63
        if kind > 31 or not stream[at + 2] & 128:
            continue
        if begin is not None:
            return stream[:begin] + stream[match.start():]
        if kind in (1, 3, 5, 7, 9):
            begin = match.start()
    return None


def decode(program, stream, args=()):
    cmd = [program, "-v", "error", "-threads", "1", *args, "-f", "hevc", "-i", "pipe:0",
           "-map", "0:v:0", "-an", "-fps_mode", "passthrough", "-f", "framemd5", "-"]
    p = subprocess.run(cmd, input=stream, capture_output=True)
    diagnostics = re.sub(rb" @ 0x[\da-fA-F]+", b"", p.stderr)
    return p.returncode, p.stdout, diagnostics


def compare(stock, checked, clips):
    traces = []
    for build in (stock, checked):
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "hevc-refs-client"],
                       cwd=build, stdout=sys.stderr, check=True)
        traces.append(subprocess.check_output([build / "hevc-refs-client"]))
    if traces[0] != traces[1]:
        for a, b in zip(*(t.splitlines() for t in traces)):
            if a != b:
                raise ValueError(f"output queue differs\nstock {a!r}\nSurface {b!r}")
        raise ValueError("output queue traces have different lengths")
    rows = []
    for clip in clips:
        data = clip.read_bytes()
        cases = [("original", data, ())]
        damaged = remove_reference(data)
        if damaged is not None:
            cases += [("missing reference", damaged, ()),
                      ("output corrupt", damaged, ("-flags", "+output_corrupt"))]
        for label, payload, args in cases:
            ref, got = [decode(b / "ffmpeg", payload, args) for b in (stock, checked)]
            if got != ref or (label == "original" and ref[0] != 0):
                raise ValueError(f"{clip.name} {label}: exit {ref[0]} / {got[0]}, "
                                 f"stock {ref[2][-500:]!r}, Surface {got[2][-500:]!r}")
            frames = sum(line.startswith(b"0,") for line in got[1].splitlines())
            rows.append(dict(stream=clip.name, case=label, frames=frames,
                             status=got[0], diagnostics=len(got[2].splitlines())))
    return dict(queue_cases=len(traces[0].splitlines()), decode=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    parser.add_argument("clips", type=Path, nargs="+")
    args = parser.parse_args()
    print(json.dumps(compare(args.stock.resolve(), args.checked.resolve(), args.clips), indent=2))
