"""Compare every visible VP8 frame across the decoder's picture-storage modes."""
import argparse
from contextlib import ExitStack
from pathlib import Path
import subprocess


def compare(stock, candidate, source, threads, mode):
    args = [
        "-v", "error", "-nostdin", "-threads", str(threads), "-thread_type", mode,
        "-c:v", "vp8", "-i", source, "-map", "0:v:0", "-noautoscale",
        "-fps_mode", "passthrough", "-c:v", "rawvideo", "-threads", "1",
        "-pix_fmt", "yuv420p", "-f", "rawvideo", "pipe:1",
    ]
    with ExitStack() as scope:
        readers = []
        for exe in (stock, candidate):
            process = scope.enter_context(subprocess.Popen([exe, *args], stdout=subprocess.PIPE))
            scope.callback(process.kill)
            readers.append(process)
        offset = 0
        while True:
            left, right = (process.stdout.read(65536) for process in readers)
            if left != right:
                raise ValueError(f"{mode}/{threads} differs at block starting at byte {offset}")
            if not left:
                break
            offset += len(left)
        for process in readers:
            if process.wait():
                raise subprocess.CalledProcessError(process.returncode, process.args)
        if not offset:
            raise ValueError(f"{source} produced no decoded frames")
        return offset


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stock", type=Path, required=True, help="stock FFmpeg build directory")
    parser.add_argument("--candidate", type=Path, required=True, help="Vive FFmpeg build directory")
    parser.add_argument("--input", type=Path, required=True, help="VP8 sample, such as FATE frame_size_change.webm")
    args = parser.parse_args()
    for threads, mode in ((1, "frame"), (4, "slice"), (4, "frame")):
        size = compare(args.stock / "ffmpeg", args.candidate / "ffmpeg", args.input, threads, mode)
        print(f"{mode}/{threads} matched {size} decoded bytes")
