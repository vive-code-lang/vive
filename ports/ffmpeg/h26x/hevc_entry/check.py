"""Compare serial and wavefront HEVC decodes with pinned FFmpeg."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def decode(program, payload, threads):
    process = subprocess.run([program, "-v", "error", "-threads", str(threads), "-thread_type", "slice",
                              "-f", "hevc", "-i", "pipe:0", "-map", "0:v:0", "-an",
                              "-fps_mode", "passthrough", "-f", "framemd5", "pipe:1"],
                             input=payload, capture_output=True)
    return process.returncode, process.stdout


def compare(stock, checked, clips):
    rows = []
    for program in (stock, checked):
        subprocess.run(["make", "-f", "Makefile", "-f", HERE / "client.mk", "hevc-entry-client"],
                       cwd=program.parent, stdout=sys.stderr, check=True)
    for clip in clips:
        payload = clip.read_bytes()
        # Cut through the final VCL NAL to leave an incomplete coding tree.
        starts = [m.end() for m in re.finditer(rb"\x00\x00(?:\x00)?\x01", payload)
                  if m.end() < len(payload) and (payload[m.end()] >> 1 & 63) <= 31]
        cases = [("intact", payload)]
        if starts:
            cases.append(("truncated", payload[:(starts[-1] + len(payload)) // 2]))
        for label, data in cases:
            for threads in (1, 4):
                if label == "intact":
                    baseline, actual = [decode(program, data, threads) for program in (stock, checked)]
                    frame_marker = b"0,"
                else:
                    def damaged(program):
                        p = subprocess.run([program.parent / "hevc-entry-client", str(threads)],
                                           input=data, capture_output=True, check=True)
                        return p.returncode, p.stdout
                    baseline, actual = [damaged(program) for program in (stock, checked)]
                    frame_marker = b"F "
                if baseline != actual or (label == "intact" and actual[0]):
                    raise ValueError(f"{clip.name} {label}, {threads} thread(s): "
                                     f"stock {baseline[0]}, Surface {actual[0]}")
                rows.append(dict(stream=clip.name, input=label, threads=threads, status=actual[0],
                                 frames=sum(line.startswith(frame_marker) for line in actual[1].splitlines())))
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("checked", type=Path)
    parser.add_argument("clips", type=Path, nargs="+")
    args = parser.parse_args()
    print(json.dumps(compare(args.stock, args.checked, args.clips), indent=2))
