"""Check that a complete Matroska video packet reaches stdout while Y4M stdin is still open."""
import argparse
import asyncio
import json
from pathlib import Path
import random
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from encode.check import arguments, compare_observation, observe


async def stream(exe, media, withheld, capture, reference, probe):
    cmd = [exe, "-v", "error", *arguments("pipe:0", "pipe:1", threads=1)]
    child = await asyncio.create_subprocess_exec(*cmd, stdin=asyncio.subprocess.PIPE,
                                                stdout=asyncio.subprocess.PIPE)
    try:
        child.stdin.write(media[:-withheld])
        # The feeder may still be waiting on the kernel, but it has no access to the withheld tail.
        prefix = await asyncio.wait_for(child.stdout.readexactly(32768), 30)
        initial = capture.with_suffix(".prefix.mkv")
        initial.write_bytes(prefix)
        packets = observe(probe, initial, nofill=True)["packets"]
        first = reference["packets"][0]
        assert packets and packets[0] == first, "no complete reference packet before stdin EOF"
        child.stdin.write(media[-withheld:])
        child.stdin.close()
        tail = await asyncio.wait_for(child.stdout.read(), 30)
        if await child.wait():
            raise RuntimeError(f"{exe} failed while closing the live output")
        capture.write_bytes(prefix + tail)
        full = observe(probe, capture, nofill=True)
        compare_observation("live output", full, reference)
        return {"bytes_before_input_eof": len(prefix), "first_payload_bytes": len(first["data"]),
                "first_pts": first["pts"], "completed_packets": len(full["packets"]),
                "output_bytes": capture.stat().st_size}
    finally:
        if child.returncode is None:
            child.kill()
            await child.wait()


async def run(stock, public):
    width, height, frames = 128, 96, 128
    header = f"YUV4MPEG2 W{width} H{height} F25:1 Ip A1:1 C420jpeg\n".encode()
    rng = random.Random(354)
    plane_bytes = width * height * 3 // 2
    media = header + b"".join(b"FRAME\n" + rng.randbytes(plane_bytes) for _ in range(frames))
    withheld = 8 * (6 + plane_bytes)
    with TemporaryDirectory(prefix="vive-buffered-live-") as tmp:
        folder = Path(tmp)
        baseline = folder / "stock.mkv"
        with baseline.open("wb") as out:
            subprocess.run([stock / "ffmpeg", "-v", "error", *arguments("pipe:0", "pipe:1", threads=1)],
                           input=media, stdout=out, check=True)
        reference = observe(stock / "ffprobe", baseline, nofill=True)
        assert len(reference["packets"]) == frames
        result = {"input_bytes": len(media), "withheld_bytes": withheld, "withheld_frames": 8}
        for name, exe in (("stock", stock / "ffmpeg"), ("vive", public)):
            result[name] = await stream(exe, media, withheld, folder / (name + "-live.mkv"), reference, stock / "ffprobe")
        return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock-build", type=Path, required=True)
    parser.add_argument("--public", type=Path, required=True)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    report = json.dumps(asyncio.run(run(args.stock_build, args.public)), indent=2) + "\n"
    if args.report:
        args.report.write_text(report)
    print(report, end="")
