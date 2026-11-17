"""Compare Theora identification, quantizers and Huffman tables after complete or damaged header packets."""
import argparse
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from upstream.avclient import client_link
from upstream.video_decoder_check import Tape, client as public_client


def client(build, out, include):
    link = client_link(build)
    i = link.index('ffprobe_g')
    link[i:i + 1] = [out, '-std=c11', '-DHAVE_AV_CONFIG_H', '-DBUILDING_avcodec',
                     '-I', build, '-I', (build / 'src').resolve(),
                     *(['-I', include] if include else []), HERE / 'check.c']
    log = out.with_suffix(".build.log")
    with log.open("wb") as output:
        result = subprocess.run(link, cwd=build, stdout=output, stderr=subprocess.STDOUT)
    if result.returncode:
        sys.stderr.write(log.read_text())
        result.check_returncode()
    return out


def parts(data):
    if data[:2] == b'\x00*':
        out, at = [], 0
        for _ in range(3):
            n = int.from_bytes(data[at:at + 2], 'big')
            out.append(data[at + 2:at + 2 + n])
            at += n + 2
        return out
    assert data[0] == 2
    at, lengths = 1, []
    for _ in range(2):
        n = 0
        while data[at] == 255:
            n += 255
            at += 1
        lengths.append(n + data[at])
        at += 1
    p, q = lengths
    return data[at:at + p], data[at + p:at + p + q], data[at + p + q:]


def edited(data, at, value):
    copy = bytearray(data)
    copy[at:at + len(value)] = value
    return bytes(copy)


def variations(ident, setup):
    yield [(0, ident), (1, setup)]
    yield [(1, setup), (0, ident), (1, setup)]
    for at, value in ((10, b'\0\0'), (14, b'\0\0\x10'), (20, b'\xff\xff'),
                      (22, b'\x80\0\0\x01'), (22, b'\0'*4), (30, b'\0'*3),
                      (7, b'\0'*3), (7, b'\x03\x01\xff'), (36, b'\x02')):
        yield [(0, edited(ident, at, value)), (0, ident)]
    for n in (7, 10, 31, len(ident) - 1):
        yield [(0, ident[:n]), (0, ident)]
    for n in sorted({7, 10, 12, 32, len(setup)//2, len(setup) - 16, len(setup) - 1}):
        yield [(0, ident), (1, setup[:n]), (1, setup)]
    for where in (8, len(setup)//4, len(setup) - 24):
        yield [(0, ident), (1, edited(setup, where, b'\xff'*6)), (1, setup)]


def main():
    p = argparse.ArgumentParser(description=__doc__)
    for name in ('stock', 'checked', 'include', 'samples', 'work'):
        p.add_argument('--' + name, required=True, type=Path)
    a = p.parse_args()
    w = a.work.resolve(); w.mkdir(parents=True, exist_ok=True)
    native = a.stock.resolve(); checked = a.checked.resolve()
    exe = [client(native, w/'native-headers', None), client(checked, w/'checked-headers', a.include.resolve())]
    public = public_client(native, w/'native-public')
    cases = []
    for sample in ('vp3/offset_test.ogv', 'vp3/coeff_level64.mkv'):
        tape = w/(Path(sample).stem + '.tape')
        subprocess.run([public, 'dump', a.samples/sample, tape], check=True, capture_output=True)
        ident, _, setup = parts(Tape.read(tape).header[16:])
        for seq in variations(ident, setup):
            cases.extend((crop, seq) for crop in (0, 1))
    data = bytearray(struct.pack('<I', len(cases)))
    for crop, seq in cases:
        data.extend(struct.pack('<II', crop, len(seq)))
        for kind, packet in seq:
            data.extend(struct.pack('<II', kind, len(packet)) + packet)
    results = []
    for name, program in zip(('stock', 'checked'), exe):
        run = subprocess.run([program], input=data, capture_output=True, check=True)
        errors = re.sub(rb' @ (?:0x)?[0-9a-fA-F]+\]', b' @ ...]', run.stderr)
        (w/(name + '.stderr')).write_bytes(errors)
        results.append((run.stdout, errors))
    if results[0] != results[1]:
        for i, (left, right) in enumerate(zip(*[r[0] for r in results])):
            if left != right:
                raise ValueError(f'header state differs at byte {i}: {left} vs {right}')
        raise ValueError('size or diagnostics differ')
    summary = {'sequences': len(cases), 'header_calls': sum(len(seq) for _, seq in cases),
               'state_bytes': len(results[0][0]), 'diagnostic_lines': len(results[0][1].splitlines())}
    (w/'report.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
