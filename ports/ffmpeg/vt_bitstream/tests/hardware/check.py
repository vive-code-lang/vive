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


def capture(tool, clip, output):
    with output.open("wb") as pixels:
        result = subprocess.run([tool, clip], stdout=pixels, stderr=subprocess.PIPE)
    match = SUMMARY.search(result.stderr)
    if not match:
        raise RuntimeError(f"{tool} exited {result.returncode} on {clip}: {result.stderr[-500:]!r}")
    return Decode(result.returncode, *map(int, match.groups()))


def check(stock, checked, clips):
    tools = [client(stock), client(checked)]
    accepted = frames = size = 0
    for clip in clips:
        with tempfile.TemporaryDirectory() as tmp:
            outputs = [Path(tmp) / name for name in ("stock", "checked")]
            a, b = [capture(tool, clip, output) for tool, output in zip(tools, outputs)]
            if a != b or not filecmp.cmp(*outputs, shallow=False):
                raise AssertionError((clip, a, b, "status, frame metadata or pixel bytes differ"))
        if a.frames != a.hardware:
            raise AssertionError((clip, a, "frame without confirmed hardware session"))
        accepted += a.exit_code == 0
        frames += a.frames
        size += a.bytes
        print(f"{clip.name} returned {a.status} with {a.hardware} hardware frames and {a.bytes} bytes")
    if not accepted:
        raise RuntimeError("No input completed a hardware decode in either build")
    print(f"{accepted} complete hardware decodes, {len(clips) - accepted} matching refusals or incomplete decodes, "
          f"{frames} hardware frames and {size} matching downloaded bytes")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("stock", type=Path)
    cli.add_argument("checked", type=Path)
    cli.add_argument("clips", nargs="+", type=Path)
    args = cli.parse_args()
    check(args.stock.resolve(), args.checked.resolve(), [p.resolve(strict=True) for p in args.clips])
