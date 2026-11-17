"""Compare AVC macroblock syntax through the public decoder, including prefix errors."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

PORT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(PORT))
from h264_nal_check import escaped, pack_bits, pcm_fixture, ue


def decode(executable, data):
    command = [executable, "-hide_banner", "-v", "error", "-xerror", "-threads", "1",
               "-f", "h264", "-i", "pipe:0", "-map", "0:v:0", "-fps_mode", "passthrough",
               "-pix_fmt", "yuv420p", "-f", "rawvideo", "pipe:1"]
    result = subprocess.run(command, input=data, capture_output=True)
    errors = re.sub(rb" @ (?:0x)?[0-9a-fA-F]+\]", b" @ codec]", result.stderr)
    return result.returncode, result.stdout, errors


def p_slice(frame, body):
    # One-reference Baseline P slice, POC type 2, no reordering or deblocking.
    header = ue(0) + ue(0) + ue(0) + f"{frame:04b}" + "000" + ue(0) + ue(1)
    return b"\0\0\1\x41" + escaped(pack_bits(header + body + "1"))


def check(stock, candidate):
    stream, pixels = pcm_fixture()
    prefix, frame1, *_ = stream.split(b"\0\0\1\x65")
    first = prefix + b"\0\0\1\x65" + frame1
    cases = [("three literal pictures", stream, pixels, None),
             ("skipped P picture", first + p_slice(1, ue(1)), pixels[:384] * 2, None),
             ("skip exceeds picture", first + p_slice(1, ue(2)), None, b"mb_skip_run 2 is invalid"),
             ("invalid P macroblock", first + p_slice(1, ue(0) + ue(31)), None, b"mb_type 26 in P slice")]
    for cut in (0, 1, 9, 53, 191, 371):
        cases.append((f"PCM short by {384-cut}", first + p_slice(1, ue(0) + ue(30)) + bytes(cut),
                      None, b"Not enough data for an intra PCM block"))
    for frame, marker in ((0, 25), (1, 26), (2, 63), (3, 8191)):
        idr_header = ue(0) + ue(2) + ue(0) + "0000" + ue(frame % 2) + "00" + ue(0) + ue(1)
        chunk = b"\0\0\1\x65" + escaped(pack_bits(idr_header + ue(marker) + "1"))
        cases.append((f"IDR block code {marker}", first + chunk, None,
                      b"Not enough data" if marker == 25 else b"slice too large"))
    summary = []
    for label, data, expected, diagnostic in cases:
        old, new = decode(stock, data), decode(candidate, data)
        if old != new:
            raise AssertionError((label, old[0], new[0], len(old[1]), len(new[1]), old[2], new[2]))
        if expected is not None and (old[0] or old[1] != expected):
            raise AssertionError((label, old[0], len(old[1]), old[2]))
        if diagnostic and (not old[0] or diagnostic not in old[2]):
            raise AssertionError((label, old[0], old[2]))
        summary.append({"case": label, "status": old[0], "decoded_bytes": len(old[1])})
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    report = check(args.stock, args.candidate)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(f"{len(report)} intact and malformed AVC streams matched")
