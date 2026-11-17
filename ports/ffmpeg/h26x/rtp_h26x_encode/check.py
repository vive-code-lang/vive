"""Compare actual RTP datagrams, debug events and muxer state against pinned FFmpeg."""
import argparse
from collections import Counter
import json
from pathlib import Path
import random
import re
import struct
import subprocess

HERE = Path(__file__).resolve().parent
START = re.compile(rb"\x00\x00(?:\x00)?\x01")


def packet(units, width):
    if width:
        return b"".join(len(n).to_bytes(width, "big") + n for n in units)
    return b"".join((b"\0\0\1" if i % 2 else b"\0\0\0\1") + n for i, n in enumerate(units))


def nal(rng, hevc, size, kind):
    first = (kind & 63) << 1 if hevc else (kind & 31) | (rng.randrange(4) << 5)
    data = bytes([first, 1]) + bytes(rng.randrange(4, 255) for _ in range(max(0, size - 2)))
    return data[:size]


def cases(stock, clips):
    rng = random.Random(6293)
    for hevc in (0, 1):
        for mode0 in (0, 1):
            for width in range(5):
                for capacity in (4, 6, 9, 16, 33, 253):
                    flags = hevc | mode0 << 1
                    lengths = (0, 1, capacity - 3, capacity - 1, capacity,
                               capacity + 1, min(capacity * 2 + 1, 255))
                    units = [nal(rng, hevc, n, i + rng.randrange(64)) for i, n in enumerate(lengths)]
                    yield 'payload bounds', capacity, flags, width, [packet(units, width), packet(units[::-1], width)]
                    for _ in range(4):
                        groups = [[nal(rng, hevc, rng.randrange(min(2 * capacity, 255)), rng.randrange(64))
                                   for _ in range(rng.randrange(1, 10))] for _ in range(2)]
                        yield 'mixed units', capacity, flags | 4, width, [packet(g, width) for g in groups]
                    if width:
                        prefix = packet(units[1:3], width)
                        bad = b"\xff" * width + b"\x07xyz"
                        short = b"\x00" * (width - 1)
                        yield 'truncated lengths', capacity, flags | 4, width, [bad, prefix + bad, prefix + short]
                    else:
                        yield 'start codes', capacity, flags | 4, width, [b"", b"\0\0\1", b"before\0\0\0\1\0\0\1", b"\0" * 8,
                                                                      b"\0\0\0\1\0\0\0\1\x01"]
    for path in clips:
        hevc = 'hevc' in str(path).lower() or path.suffix.lower() in ('.h265', '.hevc')
        info = subprocess.run([stock/'ffprobe', '-v', 'error', '-f', 'hevc' if hevc else 'h264',
                               '-show_packets', '-show_entries', 'packet=pos,size', '-of', 'json', path],
                              capture_output=True, check=True)
        frames = []
        with path.open('rb') as f:
            for pkt in json.loads(info.stdout)['packets'][:4]:
                f.seek(int(pkt['pos']))
                frames.append(f.read(int(pkt['size'])))
        if not frames:
            raise ValueError(f'no input packets in {path}')
        for capacity in (128, 257, 1200):
            for mode0 in (0, 1):
                for width in (0, 4):
                    access = [packet(START.split(frame)[1:], width) for frame in frames] if width else frames
                    yield path.name, capacity, int(hevc) | mode0 << 1, width, access


def compare(stock, vive, clips):
    fixtures = list(cases(stock, clips))
    control = bytearray()
    for _, limit, flags, width, access in fixtures:
        control.extend(struct.pack('>HBBHH', limit, flags, width, len(access), 65534))
        for frame in access:
            control.extend(struct.pack('>I', len(frame)) + frame)
    def run_client(build):
        subprocess.run(['make','-f','Makefile','-f',HERE/'client.mk','rtp-h26x-client'], cwd=build, check=True)
        return subprocess.run([build/'rtp-h26x-client'], input=control, capture_output=True, check=True).stdout
    runs = [memoryview(run_client(p)) for p in (stock, vive)]
    offset = [0, 0]
    stats = Counter()
    for i, (name, _, flags, _, access) in enumerate(fixtures):
        result = []
        for j, run in enumerate(runs):
            pos = offset[j]
            fields = struct.unpack_from('>8I', run, pos)
            pos += 32
            size, logs = fields[-2:]
            result.append((fields, run[pos:pos + size], run[pos + size:pos + size + logs]))
            offset[j] = pos + size + logs
        if result[0] != result[1]:
            raise ValueError(f'case {i} ({name}): {[r[0] for r in result]}, '
                             f'bytes match {result[0][1] == result[1][1]}, logs match {result[0][2] == result[1][2]}')
        fields, wire, log = result[0]
        pos = 0
        while pos < len(wire):
            n = struct.unpack_from('>I', wire, pos)[0]
            pos += 4
            if n < 12 or n > len(wire)-pos:
                raise ValueError(f'malformed captured RTP datagram ({i}, {n})')
            stats['datagrams'] += 1
            stats['markers'] += wire[pos+1] >> 7
            if struct.unpack_from('>H',wire,pos+2)[0] == 0:
                stats['sequence wraps'] += 1
            pos += n
        stats['registered frame writes' if not flags & 4 else 'direct calls'] += len(access)
        stats['diagnostics'] += bytes(log).count(b'\n')
    if any(len(buf) != pos for buf,pos in zip(runs,offset)):
        raise ValueError('client output left over')
    # A header-only fragment cannot advance. Make sure the next complete NAL
    # can still be delivered when the caller supplies such a tiny MTU.
    for hevc, small in ((0, b'\x09'), (1, b'\x42\x01')):
        frame = packet([b'\x42\x01abcdef', small], 1)
        tiny = struct.pack('>HBBHHI', 2 + hevc, hevc, 1, 1, 65534, len(frame)) + frame
        raw = subprocess.run([vive/'rtp-h26x-client'], input=tiny, capture_output=True, check=True).stdout
        state = struct.unpack_from('>8I',raw)
        wire = raw[32:32+state[-2]]
        if state[0] != 65535 or len(wire) != 16 + len(small) or wire[5] != 0xe9 or wire[16:] != small:
            raise ValueError(f'header-only MTU: {state}; {wire.hex()}')
    print(f'{len(fixtures)} packetizations matched stock; ' + ', '.join(f'{n} {key}' for key,n in stats.items()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stock',type=Path)
    parser.add_argument('vive',type=Path)
    parser.add_argument('clips',type=Path,nargs='+')
    args = parser.parse_args()
    compare(args.stock.resolve(), args.vive.resolve(), args.clips)
