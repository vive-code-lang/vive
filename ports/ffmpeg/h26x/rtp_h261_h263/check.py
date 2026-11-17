"""Compare three registered RTP payload formats on real and synthetic H.26x pictures."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import struct
import subprocess

HERE = Path(__file__).resolve().parent
H261, H263, H263P, RFC2190 = 8, 16, 16 | 32, 16 | 64


def encode(exe, codec):
    raw = subprocess.check_output([exe, codec])
    pos = 0
    frames = []
    while pos < len(raw):
        n, m = struct.unpack_from('>II', raw, pos)
        pos += 8
        frames.append((raw[pos:pos+n], raw[pos+n:pos+n+m]))
        pos += n + m
    if len(frames) != 6 or (codec == 'h263' and not any(info for _, info in frames)):
        raise ValueError(f'{codec} encoder did not return six frames and its requested side data')
    return frames


def metadata(rng, n, capacity):
    data = bytearray()
    pos = 0
    while pos < n:
        bit = 8 * pos + rng.randrange(8)
        data.extend(struct.pack('<IBBHbbbb', bit, rng.randrange(32), rng.randrange(32), rng.randrange(512),
                                *(rng.randrange(-64, 64) for _ in range(4))))
        pos += rng.randrange(1, capacity + 2)
    return bytes(data)


def controls(stock, clips):
    rng = random.Random(219046294587)
    for mode in (H261, H263, H263P | 64, RFC2190):
        for capacity in (9, 12, 16, 27, 64, 127):
            for variant in range(16):
                frames = []
                for n in (1, capacity - 1, capacity, capacity + 1, capacity * 4 + variant):
                    data = bytearray(rng.randbytes(n))
                    if n >= 6 and variant & 1:
                        if mode == H261:
                            data[:2] = b'\0\1'
                        else:
                            data[:6] = struct.pack('>IH', (32 << 10) | (rng.randrange(256) << 2),
                                                   rng.randrange(8) << 10 | rng.randrange(16) << 6)
                    for pos in range(2 + variant % 6, n - 3, capacity + variant):
                        if variant & 2:
                            data[pos:pos+3] = b'\0\1\x81' if mode == H261 else b'\0\0\x81'
                    side = metadata(rng, n, capacity - 8) if mode == RFC2190 and variant & 4 else b''
                    if side and variant & 8:
                        side += b'partial'
                    frames.append((bytes(data), side))
                yield mode, capacity, frames
    # Removing a zero pair still advances the source at this header-only MTU.
    yield H263, 2, [(b'\0\0\0\0', b'')]
    for codec, modes in (('h261', (H261,)), ('h263', (H263, H263P | 64, RFC2190))):
        frames = encode(stock/'rtp-legacy-client', codec)
        for capacity in (93, 251, 1213):
            for mode in modes:
                yield mode, capacity, frames
    for clip in clips:
        info = json.loads(subprocess.check_output([stock/'ffprobe','-v','error','-f','h263','-show_packets',
                          '-show_entries','packet=pos,size','-of','json',clip],stderr=subprocess.DEVNULL))
        fs = []
        with clip.open('rb') as f:
            for pkt in info['packets'][:8]:
                f.seek(int(pkt['pos']))
                fs.append((f.read(int(pkt['size'])), b''))
        if not fs:
            raise ValueError(f'no H.263 packets in {clip}')
        for mode in (H263, RFC2190):
            for capacity in (251, 1213):
                yield mode, capacity, fs


def compare(stock, candidate, clips):
    for build in (stock, candidate):
        subprocess.run(['make','-f','Makefile','-f',HERE/'client.mk','rtp-legacy-client'],cwd=build,check=True)
    cases = list(controls(stock, clips))
    input_data = bytearray()
    for mode, capacity, frames in cases:
        input_data += struct.pack('>HBBHH',capacity,mode,0,len(frames),65534)
        for data, side in frames:
            input_data += struct.pack('>I',len(data)) + data
            if mode & H263:
                input_data += struct.pack('>I',len(side)) + side
    runs = [memoryview(subprocess.run([b/'rtp-legacy-client'],input=input_data,capture_output=True,
                                     check=True).stdout) for b in (stock, candidate)]
    offsets = [0, 0]
    counts = Counter()
    for i, (mode, capacity, frames) in enumerate(cases):
        paired = []
        for j, run in enumerate(runs):
            pos = offsets[j]
            state = struct.unpack_from('>8I',run,pos)
            pos += 32
            n, m = state[-2:]
            paired.append((state,run[pos:pos+n],run[pos+n:pos+n+m]))
            offsets[j] = pos + n + m
        if paired[0] != paired[1]:
            same = [l == r for l,r in zip(*paired)]
            raise ValueError(f'case {i}, mode {mode}, capacity {capacity}, equal state/wire/log {same}, '
                             f'{[x[0] for x in paired]}')
        _, wire, log = paired[0]
        counts['frames'] += len(frames)
        counts['trace lines'] += bytes(log).count(b'\n')
        pos = 0
        while pos < len(wire):
            n = struct.unpack_from('>I', wire, pos)[0]
            pos += 4
            if n < 12 or n > len(wire)-pos:
                raise ValueError('invalid RTP capture')
            counts['datagrams'] += 1
            counts['markers'] += wire[pos+1] >> 7
            if mode == RFC2190:
                counts['mode B' if wire[pos+12] & 128 else 'mode A'] += 1
            pos += n
    if any(pos != len(run) for pos,run in zip(offsets,runs)):
        raise ValueError('extra client output')
    for mode, capacity in ((H261, 4), (H263, 2), (RFC2190, 8)):
        data = b'abcd'
        request = struct.pack('>HBBHHI', capacity, mode, 0, 1, 65534, len(data)) + data
        if mode & H263:
            request += b'\0' * 4
        out = subprocess.check_output([candidate/'rtp-legacy-client'], input=request)
        state = struct.unpack_from('>8I',out)
        if state[0] != 65534 or state[-2] != 0:
            raise ValueError(f'header-only MTU: {mode}, {state}')
    print(f'{len(cases)} matching RTP streams; ' + ', '.join(f'{v} {k}' for k,v in counts.items()))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock',type=Path)
    p.add_argument('vive',type=Path)
    p.add_argument('clips',type=Path,nargs='*')
    a = p.parse_args()
    compare(a.stock.resolve(), a.vive.resolve(), a.clips)
