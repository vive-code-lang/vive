#!/usr/bin/env python3
"""Compare individual and stateful registered XPM decodes against FFmpeg."""
import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import shlex
import struct
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
RESET, SKIP, NEGATIVE, REFUSE = 4, 2, 1, 8
REQUEST, RESULT = struct.Struct('=2I'), struct.Struct('=7i')


@dataclass
class Case:
    name: str
    packet: bytes
    success: bool = True
    flags: int = RESET

    def wire(self):
        return REQUEST.pack(self.flags, len(self.packet)) + self.packet


def image(keys, rows, colors, cpp=1, header=None, separator=b',\n'):
    fields = header or f'{len(rows[0]) // cpp} {len(rows)} {len(keys)} {cpp}'.encode()
    fields = [fields, *(key + b' c ' + color for key, color in zip(keys, colors)), *rows]
    return b'/* XPM */\nstatic char *image[] = {\n' + separator.join(b'"' + f + b'"' for f in fields) + b'\n};'


def cases(source):
    original = (source / 'libavcodec/xpmdec.c').read_text()
    entries = re.findall(rb'\{\s*"([A-Za-z]+)",\s*0x[0-9a-fA-F]{8}\s*\}', original.encode())
    if not entries:
        raise ValueError('The stock XPM color table is absent')
    # Use every native name in the same image, including mixed case and None.
    keys = [bytes((65 + i // 26, 65 + i % 26)) for i in range(len(entries))]
    for names in (entries, [name.swapcase() for name in entries]):
        yield Case('all named colors', image(keys, [b''.join(keys), b''.join(reversed(keys))], names, 2))
    colors = [b'#ad0', b'#A128', b'#a7B1d9', b'#A722B3D4', b'#x0f', b'#Z9!8',
              b'#', b'#a', b'#12345', b'#1234567', b'None', b'none', b'not-a-color', b'a' * 105, b'']
    for cpp in (1, 2, 3):
        k = [bytes([65 + i]) * cpp for i in range(len(colors))]
        packet = image(k, [b''.join(k), b''.join(reversed(k))], colors, cpp)
        for flags in (RESET, RESET | NEGATIVE):
            yield Case(f'colors/cpp{cpp}/{flags}', packet, flags=flags)
    # Pixel keys accept the complete 0x20..0xfe domain, including NUL-free UTF-8 bytes.
    for cpp in (1, 2, 3):
        a, b = b' ' * cpp, bytes([0xfe])*cpp
        yield Case(f'extreme keys/{cpp}', image([a,b],[a+b+b+a],[b'red',b'Blue'],cpp))
    valid = image([b'A'], [b'A'], [b'#123'])
    yield Case('ignored punctuation after assignments', image([b'A'],[b'A'],[b'red'],header=b'1 1 1 1 arbitrary'))
    yield Case('signed and leading whitespace', image([b'A'],[b'A'],[b'red'],header=b' +1\t01\n+1 +1'))
    yield Case('suffix of the final key', valid.replace(b'"A"\n};', b'"A'))
    yield Case('signature after zero', b'prefix\0ignored' + valid)
    yield Case('block and line comments', valid.replace(b'static', b'/* "garbage", */ // ",\nstatic').replace(b',\n', b',/*"*/\n'))
    yield Case('color fields before c', valid.replace(b'A c ', b'A m black g red c '))
    yield Case('no palette entry yet', image([b'A'], [b'B'], [b'red']))
    yield Case('retained palette initial', image([b'A'], [b'A'], [b'Blue']))
    yield Case('retained palette reused', image([b'B'], [b'A'], [b'red']), flags=0)
    yield Case('retained palette partially overwritten', image([b'A',b'B'],[b'A'],[b'Lime',b'Black']).replace(b'B c Black',b'B q bad'), False, 0)
    yield Case('retained palette after refusal', image([b'B'],[b'A'],[b'Black']), flags=0)
    for text in (b'/* XPM */', b'x', b'/* XPM */ broke', b'/* XPM */"1 1 1"',
                 b'/* XPM */ "1 0 1 1", x', b'/* XPM */ "1 1 0 1",x', b'/* XPM */ "1 1 -1 1",x',
                 b'/* XPM */ "1 1 224 1",x', b'/* XPM */ "1 1 1 0",x', b'/* XPM */ "1 1 1 -1",x',
                 b'/* XPM */"1 1 1 5", ', b'/* XPM */ "1 1 1 1"', b'/* XPM */ "1 1 1 1",',
                 b'/* XPM */ /* unterminated', b'/* XPM *///unterminated', valid.replace(b'A c', b'\x1f c'),
                 valid.replace(b'A c',b'\xff c'), valid.replace(b'c #123',b'g #123'), valid.replace(b'c #123',b'g\x00c #123'),
                 valid.replace(b'"A"\n',b'"\xff"\n'), valid.replace(b'"A"\n',b'"\x1f"\n'),
                 valid.replace(b'1 1 1 1', b'1 2 1 1'), valid.replace(b'A c #123', b'\x01 c white')):
        yield Case('malformed/' + repr(text[:35]), text, False)
    cpp4 = image([b'AAAA'], [b'AAAA'], [b'blue'], 4)
    yield Case('four-byte table allocation refusal', cpp4, False)
    yield Case('skip before four-byte table allocation', cpp4, False, RESET | SKIP)
    yield Case('allocator refusal', valid, False, RESET | REFUSE)
    yield Case('skip before color parsing', valid.replace(b'c #123', b'invalid'), False, RESET | SKIP)


def config(build):
    return dict(line.split('=', 1) for line in (build / 'ffbuild/config.mak').read_text().splitlines()
                if '=' in line and ':=' not in line)


def observe(build, binary, data):
    cfg = config(build)
    libs = ['avcodec', *cfg['avcodec_FFLIBS'].split()]
    archives = [build / f'lib{lib}/lib{lib}.a' for lib in libs]
    flags = [arg for lib in libs for arg in shlex.split(cfg[f'EXTRALIBS-{lib}'])]
    subprocess.run([*shlex.split(cfg['CC']), '-O2', '-I', build, '-I', cfg['SRC_PATH'], HERE / 'probe.c',
                    *archives, *shlex.split(cfg['LDFLAGS']), *flags, '-o', binary], cwd=build, check=True)
    return subprocess.run([binary], input=data, stdout=subprocess.PIPE, check=True).stdout


def records(output):
    at = 0
    while at < len(output):
        values = RESULT.unpack_from(output, at)
        at += RESULT.size
        size = values[-1] + values[-2]
        yield values, output[at:at + size]
        at += size
    assert at == len(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stock', type=Path, required=True)
    parser.add_argument('--vive', type=Path, required=True)
    parser.add_argument('samples', nargs='*', type=Path, help='additional XPM images')
    args = parser.parse_args()
    stock, vive = args.stock.resolve(), args.vive.resolve()
    fixtures = list(cases(Path(config(stock)['SRC_PATH'])))
    fixtures.extend(Case(str(sample), sample.read_bytes()) for sample in args.samples)
    data = b''.join(case.wire() for case in fixtures)
    with tempfile.TemporaryDirectory() as tmp:
        expected = observe(stock, Path(tmp) / 'stock', data)
        actual = observe(vive, Path(tmp) / 'vive', data)
    for case, ref, got in zip(fixtures, records(expected), records(actual), strict=True):
        assert ref == got, (case.name, ref[0], got[0], ref[1][:64], got[1][:64])
        assert case.success == (got[0][0] >= 0), (case.name, got[0])
    print(f'{len(fixtures)} registered XPM cases matched frames, status, format, dimensions, allocation and diagnostics')


if __name__ == '__main__':
    main()
