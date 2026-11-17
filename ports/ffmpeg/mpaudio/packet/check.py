"""Compare regular MPEG packets at the decoder callback and public send/receive ABI."""
import argparse
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from ports.ffmpeg.mpaudio.adu.check import DENY, FLUSH, link, packets


def corrupt_side(frame, kind):
    raw = int.from_bytes(frame[:4], 'big')
    lsf = (raw >> 19 & 3) != 3
    channels = 1 if raw >> 6 & 3 == 3 else 2
    first = (4 if raw >> 16 & 1 else 6) * 8
    first += (8 + channels) if lsf else (18 if channels == 1 else 20)
    offset, width, value = ((first + 12, 9, 511) if kind == 'big' else
                            (first + 29 + (9 if lsf else 4), 3, 4))
    data = bytearray(frame)
    for i in range(width):
        mask = 128 >> ((offset+i) & 7)
        pos = (offset+i) // 8
        data[pos] = data[pos] | mask if value >> (width-1-i) & 1 else data[pos] & ~mask
    return bytes(data)


def grade(reference, checked, samples, work):
    work.mkdir(exist_ok=True, parents=True)
    totals = dict(sessions=0, packets=0, frames=0, pcm_bytes=0)
    for layer in (1, 2, 3):
        if layer == 3:
            good = packets(samples / 'mpeg1-joint-crc.mp3')[0][0]
        else:
            # A complete stereo silent frame at 48 kHz with no allocated subbands.
            bitrate, size = (14, 448) if layer == 1 else (8, 384)
            header = 0xffe00000 | (3 << 19) | ((4-layer) << 17) | (1 << 16) | (bitrate << 12) | (1 << 10)
            good = header.to_bytes(4, "big").ljust(size, b"\0")
        free = good[:2] + bytes([good[2] & 15]) + good[3:]
        cases = [b'\0', b'\0\0\0', b'TAG\x00id3v1', b'\0\0TAG\0', b'junk', free,
                 good, b'\0' * 5 + good, good + good, good[:12], DENY, good, good, FLUSH, good]
        if layer == 3:
            bad = corrupt_side(good, 'big')
            cases += [bad, bad + good, b'\0\0' + bad, corrupt_side(good, 'block'), good]
        wire = work / f'layer{layer}.packets'
        with wire.open('wb') as out:
            for field in cases:
                if isinstance(field, int):
                    out.write(struct.pack('<I', field))
                else:
                    out.write(struct.pack('<I', len(field)) + field)
        for suffix in ('', 'float'):
            codec = f'mp{layer}' + suffix
            for direct in (0, 1):
                for packed in (0, 1):
                    def run(exe):
                        pcm = work / 'output.pcm'
                        r = subprocess.run([exe, codec, str(direct), '44100', str(packed), '', wire, pcm],
                                           capture_output=True, check=True)
                        return r.stdout, r.stderr, pcm.read_bytes()
                    expected, actual = run(reference), run(checked)
                    assert actual == expected, (codec, direct, packed, expected[:2], actual[:2])
                    trace, errors, audio = actual
                    assert audio and b'Header missing' in errors
                    if layer == 3:
                        assert b'big_values too big' in errors and b'invalid block type' in errors
                        if direct:
                            returns = [tuple(map(int, x.split()[1:3])) for x in trace.splitlines() if x.startswith(b'packet ')]
                            assert returns[-5:] == [(-1094995529, 0), (len(bad), 0), (len(bad)+2, 0),
                                                   (-1094995529, 0), (len(good), 1)]
                    totals['sessions'] += 1
                    totals['packets'] += trace.count(b'packet ')
                    totals['frames'] += trace.count(b'frame ')
                    totals['pcm_bytes'] += len(audio)
    print(totals)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    for key in ('stock', 'checked', 'samples', 'work'):
        p.add_argument('--' + key, type=Path, required=True)
    p.add_argument('--cc', default='cc')
    a = p.parse_args()
    a.work.mkdir(exist_ok=True, parents=True)
    for name in ('stock', 'checked'):
        link(getattr(a, name).resolve(), a.work/name, a.cc, [], [])
    grade(a.work/'stock', a.work/'checked', a.samples, a.work)
