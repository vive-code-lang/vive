"""Compare the actual FFmpeg query and percent-decoding APIs, including overlapping views."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3]))
from upstream.avclient import client_link


def executable(target, destination, cc):
    command = client_link(target)
    command[0] = cc
    command[command.index('-o') + 1] = destination
    command[1:1] = ['-I.', '-Isrc', HERE / 'observe.c']
    subprocess.run(command, cwd=target, check=True)
    return destination


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('build', type=Path)
    parser.add_argument('--cc', default=os.environ.get('CC', 'clang'))
    args = parser.parse_args()
    build = args.build.resolve()
    inputs = ['', '?', 'enabled&listen&n=7&text=a+b%2Bc', '?n', '?listen=2&enabled=1',
              '?listen%00suffix', '?text', '&&n=3&', 'N=2', 'n=2&missing=x&n=17',
              'unknown&enabled', 'n=4&text=%g+&n=200', 'n=-8', 'text=a%00b&listen',
              '?%65nabled&?listen', '?n=3%2B4&text=', 'text=' + 'x' * 511,
              'text=' + 'x' * 512, 'n=2&' + 'k' * 127 + '=yes', 'k' * 128 + '&text=retained',
              'text=' + '%41' * 171, 'text=' + '%41' * 170]
    with tempfile.TemporaryDirectory() as tmp:
        executables = [executable(build / mode, Path(tmp) / mode, args.cc) for mode in ('stock', 'vive')]
        for cases, label in [([], 'percent'), (inputs, 'query')]:
            stock, checked = [subprocess.check_output([exe, *cases]).splitlines() for exe in executables]
            if stock != checked:
                for i, (left, right) in enumerate(zip(stock, checked)):
                    if left != right:
                        raise AssertionError((label, i, left[:300], right[:300]))
                raise AssertionError((label, len(stock), len(checked)))
            if label == 'percent':
                assert b'alloc 2 1 252b' in stock and b'alloc 3 1 6120202062' in stock
                print(f'{sum(line.startswith(b"part ") for line in stock)} bounded percent decodes matched stock, including all output bytes.')
            else:
                assert b'query 3 1 0 1 1 7 6120622b63' in stock
                print(f'{sum(line.startswith(b"query ") for line in stock)} AVOption histories matched stock, including partial mutations and diagnostics.')


if __name__ == '__main__':
    main()
