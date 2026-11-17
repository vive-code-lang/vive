"""Differential for native PNG/APNG packet bytes, extradata, timing, and drain behavior."""
import argparse
import io
import json
from pathlib import Path
import shlex
import subprocess

HERE = Path(__file__).resolve().parent
FORMATS = ('rgb24', 'rgba', 'rgb48be', 'rgba64be', 'pal8', 'gray', 'ya8', 'gray16be', 'ya16be', 'monob')

def observer(build, link, output):
    flags = dict(line.split('=', 1) for line in (build / 'ffbuild/config.mak').read_text().splitlines() if '=' in line)
    libraries = ('avcodec', 'swresample', 'avutil')
    command = [flags['CC'], '-O2', '-I', build, '-I', build/'src', HERE/'observe_encode.c',
               *shlex.split(flags['LDFLAGS']), '-L', link, '-o', output,
               *(build/f'lib{lib}/lib{lib}.a' for lib in libraries)]
    for lib in libraries:
        command.extend(shlex.split(flags['EXTRALIBS-'+lib]))
    subprocess.run(command, check=True)
    return output

def count(data):
    stream = io.BytesIO(data)
    packets = total = sides = 0
    for line in iter(stream.readline, b''):
        if not line.startswith(b'packet '):
            continue
        fields = line.split()
        size, side_count = int(fields[1]), int(fields[-1])
        for _ in range(side_count):
            n = int(stream.readline().split()[-1])
            assert len(stream.read(n)) == n
        assert len(stream.read(size)) == size
        total += size
        packets += 1
        sides += side_count
    return packets, total, sides

def cases():
    for codec in ('png', 'apng'):
        for i, fmt in enumerate(FORMATS if codec == 'png' else FORMATS[:-1]):
            for pred in range(6):
                for progressive in (0, 1):
                    yield (codec, fmt, 21+i, 13+i, pred, progressive, (i+pred)%2, (-1, 0, 3, 9)[pred%4],
                           (i+pred)%3, 0)
        yield (codec, 'rgba64be', 71, 39, 5, 1, 0, 0, 1, 0)
        yield (codec, 'gray', 1, 1, 5, 1, 1, 9, 0, 0)
    yield ('apng', 'pal8', 19, 8, 4, 0, 1, 4, 0, 1)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for flag in ('stock-build', 'checked-build', 'link', 'out'):
        parser.add_argument('--'+flag, type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    commands = [observer(build, args.link, args.out/('observe-'+mode))
                for mode, build in [('stock',args.stock_build), ('checked',args.checked_build)]]
    result = dict(cases=0, packets=0, packet_bytes=0, side_data=0)
    for case in cases():
        values = [subprocess.run([exe, *map(str, case)], check=True, capture_output=True).stdout for exe in commands]
        if values[0] != values[1]:
            raise AssertionError(f'{case}: {len(values[0])} stock bytes, {len(values[1])} checked bytes')
        n, size, sides = count(values[0])
        if not case[-1] and n != (5 if case[0] == 'apng' else 1):
            raise AssertionError(f'{case}: {n} packets')
        result['cases'] += 1
        result['packets'] += n
        result['packet_bytes'] += size
        result['side_data'] += sides
    (args.out/'result.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result))

if __name__ == '__main__':
    main()
