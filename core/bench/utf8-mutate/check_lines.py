"""Compare cloned Rust and Vive line positions across arbitrary front and back reads."""
from itertools import product
from pathlib import Path
import json
import sys

from check import MAX
from text_history import compare


def cases():
    rows = set()

    def add(text, lo, hi, forks, ranks, directions):
        packed = lo | hi << 16
        for kind, fork, direction, rank in product((0, 1), forks, directions, ranks):
            mode = 2 | kind << 2 | fork << 3 | direction << 5 | rank << 13
            rows.add((len(text), packed, mode, MAX, text))

    for n in range(4):
        for units in product([b'a', b'\r', b'\n', 'é'.encode()], repeat=n):
            text = b''.join(units)
            add(text, 0, len(text), (0, 1, 3), range(2*n+2), (0, 85, 170, 255))
    for sample in ['\r\n\n🙂\r\n中\r', '\n\r\r\n\n', 'x\u0085z\u2028q\u2029r', '\r', '', 'a\nb\r\nc\nd\ne\nf\r\n']:
        text = ('!'+sample+'?').encode()
        for lo, hi in product(range(len(text)+1), repeat=2):
            add(text, lo, hi, (1,), (0, 1, 3), (85,))
        add(text, 1, len(text)-1, range(4), range(12), (0, 85, 170, 255))
    # The nearest word may include a delimiter outside the requested view.
    # Exercise each alignment with a hit at, before and beyond eight bytes.
    for pad, width, newline in product(range(8), (1,2,7,8,9,15,16,17,31), (0,6,7,8,9,14,16)):
        raw = bytearray(b'X'*pad + b'\n' + b'q'*width + b'\nZ')
        first = pad+1
        if newline < width:
            raw[first+newline] = 10
            if newline:
                raw[first+newline-1] = 13
        add(bytes(raw), first, first+width, (0,1), (0,1,2), (0,85,255))
    for text in (b'\x80', b'\xc2\n', b'\xf0\x90\x80', b'\r\n\xff'):
        add(text, 0, len(text), (0,), (0,), (0, 255))
    return sorted(rows)


def grade(issuer, out):
    result, frames = compare(issuer, out, 'lines', cases())
    def word(frame, i):
        return int.from_bytes(frame[8*i:8*i+8], 'little')
    result['selected'] = sum(word(frame, 0) == 0 for frame in frames)
    result['forks'] = sorted({word(frame, 4) for frame in frames})
    result['directions'] = sorted({word(frame, 2) for frame in frames})
    (out/'qualification.json').write_text(json.dumps(result, indent=2)+'\n')
    print(result)


if __name__ == '__main__': grade(*map(Path, sys.argv[1:]))
