"""Compare H.264 decoder output, diagnostics and process status on damaged CABAC slices."""
import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from cli_diagnostics import worker_messages

STREAMS = Path(__file__).resolve().parents[2] / "h264_pred_streams"
START = re.compile(rb"\x00\x00(?:\x00)?\x01")
CONTEXT = re.compile(rb" @ (?:0x)?[0-9a-fA-F]+\]")


def damaged(data):
    markers = list(START.finditer(data))
    slices = [
        (match.end(), markers[i + 1].start() if i + 1 < len(markers) else len(data))
        for i, match in enumerate(markers) if data[match.end()] & 31 in (1, 5)
    ]
    for packet in dict.fromkeys((0, len(slices) // 2, len(slices) - 1)):
        start, end = slices[packet]
        payload = start + 1
        size = end - payload
        for where in dict.fromkeys((0, size // 2, max(0, size - 10))):
            at = payload + where
            for value in (0, 255):
                count = min(8, end - at)
                yield (packet, where, value), data[:at] + bytes([value]) * count + data[at + count:]
        yield (packet, "truncated"), data[:payload + size // 3] + data[end:]


def observation(exe, data, stop):
    cmd = [exe, "-v", "error", "-threads", "1"]
    if stop:
        cmd.append("-xerror")
    result = subprocess.run([*cmd, "-f", "h264", "-i", "pipe:0", "-map", "0:v",
                             "-fps_mode", "passthrough", "-f", "framemd5", "pipe:1"],
                            input=data, capture_output=True)
    return result.returncode, result.stdout, CONTEXT.sub(b"]", result.stderr)


def primed_client(executable):
    build = executable.parent
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", Path(__file__).with_name("damage.mk"),
                    "avc-damage-client"], cwd=build, check=True)
    return build / "avc-damage-client"


def frame_metadata(output):
    # A framemd5 row ends in the digest. All preceding fields are stream,
    # timestamp, duration and byte count; comment lines describe the stream.
    return [row if row.startswith(b"#") else row.rsplit(b",", 1)[0] for row in output.splitlines()]


def check(stock, checked):
    counts = Counter()
    probes = [primed_client(exe) for exe in (stock, checked)]
    for source in sorted(STREAMS.glob("*.h264")):
        for condition, data in damaged(source.read_bytes()):
            traces = []
            for seed in ("0", "165"):
                a, b = (subprocess.run([probe, seed], input=data, capture_output=True,
                                       check=True).stdout for probe in probes)
                if a != b:
                    raise AssertionError((source.name, condition, "initialized output pictures", seed))
                counts["primed"] += 1
                traces.append(a)
            depends_on_destination = traces[0] != traces[1]
            counts["depends"] += depends_on_destination
            for stop in (False, True):
                old = observation(stock, data, stop)
                new = observation(checked, data, stop)
                if old[0] != new[0] or worker_messages(old[2]) != worker_messages(new[2]) or frame_metadata(old[1]) != frame_metadata(new[1]):
                    raise AssertionError((source.name, condition, stop, (old[0], new[0]),
                                          old[2][-700:], new[2][-700:]))
                if old[1] != new[1]:
                    # The caller supplied two legal initial patterns above.
                    # With concealment, bytes FFmpeg leaves untouched may vary
                    # in the stock CLI itself. Both controlled pixel histories
                    # must agree exactly before accepting such an observation.
                    if not old[2] or not depends_on_destination:
                        raise AssertionError((source.name, condition, stop, "decoded pixels"))
                    counts["uninitialized"] += 1
                counts["calls"] += 1
                counts["diagnostics"] += bool(old[2])
                counts["failed"] += old[0] != 0
    print(f"{counts['calls']} damaged CLI traces matched timing, status and diagnostics "
          f"({counts['diagnostics']} emitted errors, {counts['failed']} returned failure, "
          f"{counts['uninitialized']} uninitialized picture histories differed). "
          f"{counts['primed']} initialized public decoder traces matched all pixels and metadata "
          f"({counts['depends']} streams retained caller-supplied picture data).")

if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    args = cli.parse_args()
    check(args.stock.resolve(), args.checked.resolve())
