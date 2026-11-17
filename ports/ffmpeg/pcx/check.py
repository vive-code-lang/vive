#!/usr/bin/env python3
"""Exercise the registered PCX codecs with guarded frames and independent pixel fixtures."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
STUDY = HERE.parents[2] / 'benchmarks/studies/ffmpeg/reservation_products/images/pcx'
sys.path.insert(0, str(HERE.parent / 'upstream'))
from avclient import client_link
sys.path.insert(0, str(STUDY))
from fixtures import make


def probe(build, dest):
    command = client_link(build)
    command[command.index('-o') + 1] = str(dest)
    command[1:1] = ['-O2', '-D__real_av_malloc=av_malloc', '-I', str(build), '-I', str(build / 'src'), str(STUDY / 'registered.c')]
    subprocess.run(command, cwd=build, check=True)
    return dest


def call(binary, args, path):
    path.unlink(missing_ok=True)
    run = subprocess.run([binary, *map(str, args), path], stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True)
    # The last two fields are the wall and process CPU clocks of the original benchmark.
    return run.stdout.split()[:-2], path.read_bytes() if path.exists() else None


def check(stock, vive, work):
    product = work / 'output'
    count = 0
    for fmt in ('rgb8','bgr8','rgb4_byte','bgr4_byte','gray','rgb24','pal8','monob'):
        for width in (64,65,130):
            outputs = []
            for stride in (8,-8):
                args = ('encode', fmt, width, 4, stride, 0, 1)
                expected = call(stock, args, product)
                actual = call(vive, args, product)
                assert actual[0][:3] == [b'encode',b'0',b'0'] and actual[1], (args, actual[0])
                assert actual == expected, (args, actual[0], expected[0])
                outputs.append(actual)
                count += 1
            assert outputs[0] == outputs[1], (fmt, width, 'orientation')
    for bits, planes in ((1,1),(1,2),(1,3),(1,4),(2,1),(4,1),(8,1),(8,3)):
        for compressed in (0,1):
            f, pixels = make(work, f'{bits}-{planes}-{compressed}', bits, planes, 39, 5, compressed, 3)
            args = ('decode', f, 0, 0, 0, 1)
            expected = call(stock, args, product)
            actual = call(vive, args, product)
            assert actual[0][:3] == [b'decode',b'0',b'0'], (args, actual[0])
            assert actual[1] == pixels.read_bytes(), (args, 'independent pixels')
            assert actual == expected, (args, actual[0], expected[0])
            count += 1
    valid, _ = make(work, 'malformed', 8, 3, 4, 3)
    data = valid.read_bytes()
    for name, broken in [('short',data[:47]), ('magic',b'\0'+data[1:]), ('depth',data[:3]+b'\x07'+data[4:]),
                         ('coordinates',data[:8]+b'\0\0'+data[10:]), ('pitch',data[:66]+b'\0\0'+data[68:])]:
        valid.write_bytes(broken)
        args = ('decode', valid, 1, 0, 0, 1)
        expected = call(stock, args, product)
        actual = call(vive, args, product)
        assert actual[1] is None and actual == expected, (name, actual[0], expected[0])
        count += 1
    return count


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock-build', type=Path, required=True)
    p.add_argument('--vive-build', type=Path, required=True)
    a = p.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        stock = probe(a.stock_build.resolve(), work / 'stock')
        vive = probe(a.vive_build.resolve(), work / 'vive')
        print(f'{check(stock, vive, work)} registered PCX cases')
