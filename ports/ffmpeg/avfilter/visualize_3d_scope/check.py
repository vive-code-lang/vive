"""Compare the registered 3D scope's pixels, timestamps and retained frames."""
import argparse
import math
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from avfilter.linked_tests import linked_tests


def render(exe, audio, channels, graph, output, frames=None):
    command = [exe, '-nostdin', '-v', 'error', '-copyts', '-filter_complex_threads', '1',
               '-f', 'f32le', '-ar', '8000', '-ac', str(channels), '-i', audio,
               '-filter_complex', f'[0:a]{graph}[v]', '-map', '[v]', '-fps_mode', 'passthrough',
               '-threads:v', '1', '-pix_fmt', 'rgba', '-c:v', 'rawvideo']
    if frames is not None:
        command.extend(['-frames:v', str(frames)])
    return subprocess.run([*command, '-f', output, 'pipe:1'], capture_output=True)


def signal(count, channels):
    return b''.join(struct.pack('<f', 0.3 * math.sin(0.117 * i + 0.73 * ch)
                                + ((17 * i + 5 * ch) % 7 - 3) / 32)
                    for i in range(count) for ch in range(channels))


def check(stock, candidate, directory):
    audio = directory / 'audio.f32'

    def compare(channels, graph, output, frames=None):
        runs = [render(exe, audio, channels, graph, output, frames) for exe in (stock, candidate)]
        for run in runs:
            if run.returncode:
                raise ValueError(f'{graph} exited {run.returncode}: {run.stderr.decode()}')
        expected, actual = (run.stdout for run in runs)
        if expected != actual:
            first = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b),
                         min(len(expected), len(actual)))
            raise ValueError(f'{graph} {output} differs at {first} '
                             f'({expected[first:first + 8].hex()} vs {actual[first:first + 8].hex()}); '
                             f'lengths {len(expected)}/{len(actual)}')
        return actual

    for channels, center in ((1, (0, 0, 0, 255)), (3, (255, 191, 127, 255))):
        audio.write_bytes(bytes(channels * 4))
        frame = compare(channels, 'a3dscope=s=15x15:r=8000:length=1', 'rawvideo')
        expected = bytearray(15 * 15 * 4)
        at = (7 * 15 + 7) * 4
        expected[at:at + 4] = bytes(center)
        if frame != expected:
            raise ValueError(f'wrong {channels}-channel center pixel: {frame[at:at + 4].hex()}')

    cameras = (
        (1, 137, 61, 37, 3, 32, ''),
        (2, 511, 79, 49, 7, 61, ''),
        (3, 711, 81, 53, 15, 79, 'fov=48:roll=22:pitch=-13:yaw=17'),
        (4, 799, 77, 59, 60, 160, 'fov=135:xzoom=0.7:yzoom=1.3:zzoom=0.45'),
        (6, 433, 75, 55, 2, 83, 'xpos=0.14:ypos=-0.21:zpos=-0.33:yaw=-28'),
        (8, 599, 71, 51, 9, 257, 'roll=-71:pitch=92:yaw=-111'),
        (2, 2201, 47, 34, 60, 400, ''),
        (3, 43, 1, 19, 1, 8000, ''),
        (2, 13, 23, 1, 1, 8000, ''),
        (3, 321, 38, 17, 5, '24000/1001', ''),
    )
    frame_count = pixel_count = 0
    for channels, samples, width, height, history, rate, camera in cameras:
        audio.write_bytes(signal(samples, channels))
        options = f's={width}x{height}:r={rate}:length={history}'
        if camera:
            options += ':' + camera
        graph = f'asetnsamples=n=13:p=0,asetpts=PTS+107,a3dscope={options}'
        data = compare(channels, graph, 'rawvideo')
        crc = compare(channels, graph, 'framecrc')
        frames = sum(1 for line in crc.splitlines() if line and not line.startswith(b'#'))
        if not frames or len(data) != frames * width * height * 4:
            raise ValueError(f'incomplete raster for {graph}')
        frame_count += frames
        pixel_count += len(data) // 4

    data = bytearray(signal(611, 3))
    specials = (0x7fc00011, 0xff800000, 0x7f800000, 0x80000000, 1)
    for i in range(0, len(data) // 4, 9):
        struct.pack_into('<I', data, i * 4, specials[i % len(specials)])
    audio.write_bytes(data)
    compare(3, 'a3dscope=s=71x51:r=152:length=5:xzoom=1.8:pitch=7', 'rawvideo')
    audio.write_bytes(signal(1901, 3))
    camera = 'a3dscope@v=s=65x47:r=60:length=6'
    commands = '0.04 a3dscope@v yaw 54;0.09 a3dscope@v xzoom 2;0.14 a3dscope@v roll -33'
    graph = f"asetnsamples=n=37:p=0,asendcmd=c='{commands}',{camera}"
    if compare(3, graph, 'rawvideo') == compare(3, camera, 'rawvideo'):
        raise ValueError('the scheduled camera changes left all pixels unchanged')
    compare(3, 'a3dscope', 'framecrc', 1)
    for option in ('fov=39', 'length=0', 'length=61', 'xzoom=0', 'r=0'):
        original, selected = [render(exe, audio, 3, 'a3dscope=' + option, 'rawvideo')
                              for exe in (stock, candidate)]
        if not original.returncode or (original.returncode, original.stdout) != (selected.returncode, selected.stdout):
            raise ValueError(f'wrong refusal for {option}')

    histories = []
    for exe in (stock, candidate):
        client, = linked_tests(exe.parent, directory, [HERE / 'tests/history.c'])
        histories.append(subprocess.check_output([client]))
    if histories[0] != histories[1]:
        raise ValueError('input ownership, OOM or error propagation differs')
    print(histories[1].decode().strip())
    print(f'{frame_count} identical timed frames and {pixel_count} RGBA pixels; '
          'center colors, runtime camera, exceptional samples, defaults and five refusals')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stock', type=Path)
    parser.add_argument('candidate', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        check(args.stock.resolve(), args.candidate.resolve(), Path(temp))
