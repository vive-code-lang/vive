"""Run the original batch of twelve complete Lena file or stdin FFmpeg commands."""
from pathlib import Path
import subprocess
import sys
import time


def main(ffmpeg, film, transport):
    data = sys.stdin.buffer.read() if transport == 'stdin' else None
    source = 'pipe:0' if data is not None else film
    argv = [ffmpeg, '-nostdin', '-v', 'error', '-threads', '1', '-f', 'ppm_pipe', '-i', source,
            '-frames:v', '1', '-f', 'rawvideo', 'pipe:1']
    frames = size = footprint = 0
    start = time.monotonic_ns()
    for _ in range(12):
        image = subprocess.run(argv, input=data, capture_output=True, check=True).stdout
        frames += 1
        size += len(image)
        footprint += image[0] + image[-1]
    print(time.monotonic_ns()-start, frames, size, footprint)


if __name__ == '__main__':
    main(Path(sys.argv[1]), Path(sys.argv[2]), sys.argv[3])
