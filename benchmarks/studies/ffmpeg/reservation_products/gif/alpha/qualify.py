"""Compare the transparency of each independent GIF against its source palette."""
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def main():
    exe, filename, route, arm = sys.argv[1:]
    raw = Path(filename).read_bytes()
    pixels = 320*180
    with tempfile.TemporaryDirectory(prefix='vive-gif-alpha-') as temp:
        folder = Path(temp)
        subprocess.run([exe, '-nostdin', '-v', 'error', '-threads', '1', '-filter_threads', '1',
                        '-f', 'rawvideo', '-pixel_format', 'pal8', '-video_size', '320x180', '-framerate', '12',
                        '-i', 'pipe:0' if route == 'pipe' else filename, '-frames:v', '12', '-c:v', 'gif',
                        '-threads', '1', '-gifimage', '1', '-global_palette', '1', '-f', 'image2',
                        folder/'frame-%02d.gif'], input=raw if route == 'pipe' else None, check=True)
        wrong = 0
        for frame in range(12):
            path = folder/f'frame-{frame+1:02d}.gif'
            wire = path.read_bytes()
            rgba = subprocess.check_output([exe, '-v', 'error', '-threads', '1', '-filter_threads', '1',
                                           '-f', 'gif', '-ignore_loop', '1', '-i', path, '-frames:v', '1',
                                           '-pix_fmt', 'bgra', '-c:v', 'rawvideo', '-f', 'rawvideo', 'pipe:1'])
            if len(rgba) != 4*pixels:
                raise ValueError('Incomplete standalone GIF')
            at = frame*(pixels+1024)
            wrong += sum((a == 0) != (idx == 0) for a, idx in zip(rgba[3::4], raw[at:at+pixels]))
            sys.stdout.buffer.write(struct.pack('<I', len(wire))+wire+rgba)
    if (arm == 'prior') != (wrong > 0):
        raise ValueError(f'{arm} displayed {wrong} incorrect alpha values')
    sys.stdout.buffer.write(struct.pack('<I', wrong))


if __name__ == '__main__':
    main()
