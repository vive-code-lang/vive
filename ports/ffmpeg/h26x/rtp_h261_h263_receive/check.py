"""Compare legacy RTP receive histories and decoded frames with FFmpeg 8.1.1."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from h26x.rtp_h261_h263.check import H261, H263, RFC2190, encode
from h26x.rtp_hevc_decode.check import RESET, PAYLOAD, RTP, Request, decode, run


def histories():
    for name in (b'H263-1998', b'H263-2000'):
        yield Request(RESET, name)
        for prefix, vrc, length in product(range(2), range(2), range(64)):
            header = struct.pack('>H', prefix << 10 | vrc << 9 | length << 3 | (length & 7))
            body = bytes((i * 27 + 39) & 255 for i in range(1 + length))
            for n in sorted({0, max(0, length + vrc - 1), length + vrc, length + vrc + 1}):
                yield Request(PAYLOAD, header + body[:n], seq=7, clock=914)
        for data in (b'', b'a', b'\x04\0abc', b'\0\0'):
            yield Request(PAYLOAD, data)
            yield Request(PAYLOAD, data, flags=128, seq=1)

    for h263, name in ((False, b'H261'), (True, b'#34')):
        reset = Request(RESET, name, seq=34 if h263 else 31)
        yield reset
        for first in (0, 64, 128, 192):
            for n in range(13 if h263 else 5):
                yield Request(PAYLOAD, bytes([first]) + b'\0' * n, clock=200)
        for endbits, startbits, trailing in product(range(8), range(8), (1, 2, 4)):
            yield reset
            start = (bytes([endbits,64,0,0]) + b'\0\0\x80\x8f\x16Body' if h263 else
                     bytes([endbits << 2,0,0,0]) + b'Start')
            yield Request(PAYLOAD, start, clock=100)
            for _ in range(2):
                flags = (startbits << 3 | trailing) if h263 else (startbits << 5 | trailing << 2)
                fragment = bytes([flags,64 if h263 else 0,0,0]) + b'\xd3\x9a\xc1\x8d'
                yield Request(PAYLOAD, fragment, clock=100, flags=2)
            yield Request(PAYLOAD, start, clock=104)
            yield Request(PAYLOAD, b'\xff', clock=105, flags=2)
            yield Request(PAYLOAD, start, clock=105, flags=130, seq=1)
        if h263:
            for mode, size in ((0,4), (128,8), (192,12)):
                for startbits, endbits, inter in product(range(8), range(8), range(2)):
                    yield reset
                    yield Request(PAYLOAD, b'\0\x40\0\0\0\0\x80\0\x04start', clock=1)
                    header = bytearray(size)
                    header[0], header[1] = mode | startbits << 3 | endbits, 64 | inter << 4
                    if size > 4:
                        header[4] = inter << 7
                    yield Request(PAYLOAD, bytes(header) + b'slice', clock=1, flags=2)
            yield reset
            yield Request(PAYLOAD, b'\x00\xc1\xe0\0', clock=1)
            yield Request(PAYLOAD, b'\x04\0abc', clock=2, flags=2)


def datagrams(build, mode, mtu, frames):
    request = bytearray(struct.pack('>HBBHH', mtu, mode, 0, len(frames), 65534))
    for data, metadata in frames:
        request += struct.pack('>I', len(data)) + data
        if mode & H263:
            request += struct.pack('>I', len(metadata)) + metadata
    raw = subprocess.run([build/'rtp-legacy-client'], input=request, capture_output=True, check=True).stdout
    wire_size = struct.unpack_from('>I', raw, 24)[0]
    pos = 32
    packets = []
    while pos < 32 + wire_size:
        n, = struct.unpack_from('>I', raw, pos)
        packets.append(raw[pos + 4:pos + 4 + n])
        pos += 4 + n
    return packets


def qualify(stock, candidate):
    for build in (stock, candidate):
        for port, client in (('rtp_hevc_decode','rtp-hevc-client'), ('rtp_h261_h263','rtp-legacy-client')):
            subprocess.run(['make','-f','Makefile','-f',HERE.parent/port/'client.mk',client],cwd=build,check=True)
    sequence = list(histories())
    reference, logs = run(stock, sequence)
    checked, actual_logs = run(candidate, sequence)
    for i, (a, b) in enumerate(zip(reference, checked)):
        if a != b:
            raise ValueError(f'request {i} ({sequence[i]}): {a} != {b}')
    if logs != actual_logs:
        raise ValueError('RTP handler diagnostics changed')
    print(f'{len(sequence)} matching state transitions, {len(logs)} diagnostics, '
          f'return codes {dict(Counter(row[0][0] for row in reference))}')

    decoded = streams = packets = 0
    kinds = (('h261', ((H261,b'H261'),)),
             ('h263', ((H263,b'H263-1998'), (H263,b'H263-2000'), (RFC2190,b'#34'))))
    for codec, handlers in kinds:
        frames = encode(stock/'rtp-legacy-client', codec)
        expected = decode(stock, b''.join(data for data, _ in frames), codec)
        for capacity, (mode, name) in product((251, 1213), handlers):
            results = []
            for build in (stock, candidate):
                wire = datagrams(build, mode, capacity, frames)
                ops = [Request(RESET, name, seq=105), *(Request(RTP,p) for p in wire)]
                events, _ = run(build, ops)
                elementary = b''.join(row[2] for row in events[1:])
                if decode(build, elementary, codec) != expected:
                    raise ValueError(f'{name!r} at {capacity}: decoded frames changed')
                results.append((wire, events))
            if results[0] != results[1]:
                raise ValueError(f'{name!r} at {capacity}: RTP packets or received events changed')
            streams += 1
            packets += len(results[0][0])
            decoded += sum(bool(re.match(rb'\s*\d+,', line)) for line in expected.splitlines())
    print(f'{streams} round trips, {packets} exact datagrams, {decoded} matching decoded pictures')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('stock', type=Path)
    p.add_argument('candidate', type=Path)
    a = p.parse_args()
    qualify(a.stock.resolve(), a.candidate.resolve())
