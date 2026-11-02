"""Check every displayed PAL8 pixel and emit the entire GIF for the receiver's byte comparison."""
from pathlib import Path
import subprocess
import sys


def main():
    program, source, expected, allowed_errors = sys.argv[1:]
    wire = subprocess.check_output([program, '-nostdin', '-v', 'error', '-threads', '1', '-filter_threads', '1',
                                    '-f', 'rawvideo', '-pixel_format', 'pal8', '-video_size', '320x180',
                                    '-framerate', '10', '-i', source, '-frames:v', '12', '-c:v', 'gif',
                                    '-threads', '1', '-f', 'gif', 'pipe:1'])
    actual = subprocess.check_output([program, '-v', 'error', '-threads', '1', '-filter_threads', '1',
                                      '-f', 'gif', '-ignore_loop', '1', '-i', 'pipe:0', '-fps_mode', 'passthrough',
                                      '-pix_fmt', 'bgra', '-c:v', 'rawvideo', '-f', 'rawvideo', 'pipe:1'], input=wire)
    wanted = Path(expected).read_bytes()
    if len(actual) != len(wanted):
        raise ValueError(f'Decoded {len(actual)} BGRA bytes, expected {len(wanted)}')
    wrong = sum(a != b for a, b in zip(memoryview(actual).cast('I'), memoryview(wanted).cast('I')))
    if wrong != int(allowed_errors):
        raise ValueError(f'Decoded {wrong} incorrect palette pixels, expected {allowed_errors}')
    sys.stdout.buffer.write(wire)


if __name__ == '__main__':
    main()
