"""Compare actual Apple hardware frames in two FFmpeg builds with VideoToolbox enabled."""
import argparse
from dataclasses import dataclass
import filecmp
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SUMMARY = re.compile(rb"^status=(-?\d+) frames=(\d+) hardware=(\d+) bytes=(\d+)$", re.MULTILINE)


@dataclass(frozen=True)
class Decode:
    exit_code: int
    status: int
    frames: int
    hardware: int
    bytes: int


def client(build):
    subprocess.run(["make", "-s", "-f", "Makefile", "-f", HERE / "client.mk",
                    "vt-decode-client", f"VT_SOURCE={HERE / 'client.c'}"], cwd=build, check=True)
    return build / "vt-decode-client"


def capture(tool, clip, output, allow_software=False):
    with output.open("wb") as pixels:
        result = subprocess.run([tool, *(["--allow-software"] if allow_software else []), clip], stdout=pixels, stderr=subprocess.PIPE)
    match = SUMMARY.search(result.stderr)
    if not match:
        raise RuntimeError(f"{tool} exited {result.returncode} on {clip}: {result.stderr[-500:]!r}")
    return Decode(result.returncode, *map(int, match.groups()))


def check(stock, checked, clips, allow_software=False, report=None):
    tools = [client(stock), client(checked)]
    accepted = frames = hardware = size = 0
    histories = []
    for clip in clips:
        with tempfile.TemporaryDirectory() as tmp:
            outputs = [Path(tmp) / name for name in ("stock", "checked")]
            a, b = [capture(tool, clip, output, allow_software) for tool, output in zip(tools, outputs)]
            if a != b or not filecmp.cmp(*outputs, shallow=False):
                raise AssertionError((clip, a, b, "status, frame metadata or pixel bytes differ"))
        if not allow_software and a.frames != a.hardware:
            raise AssertionError((clip, a, "frame without confirmed hardware session"))
        accepted += a.exit_code == 0
        frames += a.frames
        hardware += a.hardware
        size += a.bytes
        line = f"{clip.name} returned {a.status} with {a.frames} frames ({a.hardware} hardware) and {a.bytes} bytes"
        histories.append(line)
        print(line)
    if report:
        report.write_text("\n".join(histories) + "\n")
    if not accepted:
        raise RuntimeError("No input completed a VideoToolbox decode in either build")
    print(f"{accepted} complete VideoToolbox decodes, {len(clips) - accepted} matching refusals or incomplete decodes, "
          f"{hardware} hardware frames, {frames - hardware} software frames, {size} matching downloaded bytes")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    cli.add_argument("clips", nargs="+", type=Path)
    cli.add_argument("--allow-software", action="store_true", help="include VideoToolbox software sessions and report the hardware split")
    cli.add_argument("--report", type=Path, help="save the outcome for each recording")
    args = cli.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), [p.resolve(strict=True) for p in args.clips],
          args.allow_software, args.report)
