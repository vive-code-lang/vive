"""Compare Rust's Unicode trimming and cloned double-ended split positions."""
from itertools import product
from pathlib import Path
import json
import sys

from check import MAX
from text_history import compare


def cases():
    rows = set()

    def add(text, lo, hi, *, mixed=False):
        packed = lo | hi << 16
        def put(method, direction, fork, rank):
            mode = 2 | method << 2 | direction << 5 | fork << 13 | rank << 15
            rows.add((len(text), packed, mode, MAX, text))
        for method in range(1, 6):
            for rank in (0, 1):
                put(method, 0, 0, rank)
        forks, directions, ranks = ((0, 1, 3), (0, 85, 170, 255), range(8)) if mixed else ((1,), (85, 170), (0, 1, 2))
        for fork, direction, rank in product(forks, directions, ranks):
            put(0, direction, fork, rank)

    # Include every Rust White_Space scalar and its nearest valid neighbors.
    points = [*range(9, 14), 32, 0x85, 0xa0, 0x1680, *range(0x2000, 0x200b),
              0x2028, 0x2029, 0x202f, 0x205f, 0x3000]
    for code in {v+d for v in points+[0x180e, 0xfeff] for d in [-1, 0, 1]}:
        scalar = chr(code).encode()
        text = b'!' + scalar + b'x' + scalar + b'y' + scalar + b'?'
        add(text, 1, len(text)-1, mixed=True)
        for edge in range(1, len(text)):
            add(text, 1, edge)
            add(text, edge, len(text)-1)
    # Cross full ASCII words and multibyte separators at every alignment.
    body = (" " * 17 + "x" * 21 + "\u2028é" + "y" * 9 + "\x0b🙂" + "\t" * 16).encode()
    for pad in range(8):
        add(b"!" * pad + body + b"?", pad, pad + len(body), mixed=True)
    for n in range(4):
        for seq in product([b'a', b' ', b'\x0b', 'é'.encode(), '\u3000'.encode()], repeat=n):
            text=b''.join(seq)
            add(text, 0, len(text), mixed=True)
    for text in [b'', b'\x80', b'\xc2 ', b'\xf0\x90\x80', b'\xe0\x80\x80',
                 '\u0085A\u2028x\u202f🙂\u3000'.encode()]:
        for lo,hi in product(range(len(text)+1), repeat=2):
            add(text,lo,hi)
    return sorted(rows)


def grade(issuer, out):
    q,frames=compare(issuer, out, 'unicode_space', cases())
    q['selected']=sum(int.from_bytes(f[:8],'little')==0 for f in frames)
    q['methods']=sorted({int.from_bytes(f[8:16],'little') for f in frames})
    q['scope']='Three trim operations cover five Rust names. Cloned split cursors read checked subranges from both ends.'
    (out/'qualification.json').write_text(json.dumps(q,indent=2)+'\n')
    print(q)


if __name__=='__main__':
    grade(*map(Path,sys.argv[1:]))

