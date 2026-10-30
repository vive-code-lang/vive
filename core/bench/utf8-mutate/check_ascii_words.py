"""Compare ASCII trimming and mixed-direction word iteration with Rust 1.88."""
from itertools import product
from pathlib import Path
import json
import sys

from check import MAX
from text_history import compare


def cases():
    rows = set()

    def add(text, lo, hi, directions=(0, 255, 85, 170)):
        packed = lo | (hi << 16)
        def put(method, direction, rank):
            mode = 2 | (method << 2) | (direction << 5) | (rank << 13)
            rows.add((len(text), packed, mode, MAX, text))
        for method in (1, 2, 3):
            for rank in (0, 1): put(method, 0, rank)
        for direction in directions:
            for rank in range(min(len(text), 10) + 2): put(0, direction, rank)

    for n in range(4):
        for xs in product([b'a', b' ', b'\t', b'\x0b', 'é'.encode()], repeat=n):
            text = b''.join(xs)
            add(text, 0, len(text))
    for byte in range(128):
        text = bytes([byte]) + '中'.encode() + bytes([byte, 97, byte])
        add(text, 0, len(text))
    for text in ["\r\n\ta\x0c🙂\u00a0中\u2003b\x0b\r", " \t\n\x0c\ra  b\t c\n d\r e\x0cf ",
                 "abc", "é\x0b🙂", "   ", "", "a\u0085b", "x\0y", "a\tb c\nd e f g h i j k"]:
        raw = b'!' + text.encode() + b'?'
        for lo, hi in product(range(len(raw)+1), repeat=2):
            if hi < lo and hi != 0: continue
            add(raw, lo, hi)
    for raw in [b'\x80', b'\xc2', b'\xf0\x90\x80', b'\xed\xa0\x80']:
        add(raw, 0, len(raw))
    return sorted(rows)


def qualify(issuer, out):
    result, frames = compare(issuer, out, 'ascii_words', cases())
    def word(f, i): return int.from_bytes(f[8*i:8*i+8], 'little')
    result['methods'] = {str(m): sum(word(f, 1) == m for f in frames) for m in range(4)}
    result['selected'] = sum(word(f, 0) == 0 for f in frames)
    result['directions'] = sorted({word(f, 2) for f in frames if word(f, 1) == 0})
    (out/'qualification.json').write_text(json.dumps(result, indent=2)+'\n')
    print(result)


if __name__ == '__main__': qualify(*map(Path, sys.argv[1:]))
