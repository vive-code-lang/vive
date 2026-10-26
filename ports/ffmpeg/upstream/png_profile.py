"""Measure real stock and checked row functions, with the same IDAT inflated separately."""
import argparse
import csv
import json
from pathlib import Path
import shlex
import struct
import subprocess
import zlib

HERE = Path(__file__).resolve().parent
CONTENTS = ('repeating-rgba', 'noisy-reference')


def inputs(work, corpus, name):
    raw = corpus / f'{name}-512.rgba'
    png = (corpus / f'{name}-512-rows.png').read_bytes()
    assert png.startswith(b'\x89PNG\r\n\x1a\n')
    chunks = []
    i = 8
    while i < len(png):
        n, kind = struct.unpack_from('>I4s', png, i)
        data = png[i+8:i+8+n]
        assert zlib.crc32(kind + data) == struct.unpack_from('>I', png, i+8+n)[0]
        if kind == b'IHDR':
            assert struct.unpack('>IIBBBBB', data) == (512, 384, 8, 6, 0, 0, 0)
        if kind == b'IDAT':
            chunks.append(data)
        i += 12+n
    assert len(chunks) == 1 and i == len(png)
    compressed = work / f'{name}.idat'
    compressed.write_bytes(chunks[0])
    return compressed, raw


def build(stock, archive, work, guard):
    config = dict(line.split('=', 1) for line in (stock/'ffbuild/config.mak').read_text().splitlines()
                  if '=' in line)
    deps = [flag for lib in ('avcodec','avutil') for flag in shlex.split(config['EXTRALIBS-'+lib])]
    source = 'png_profile_guard.c' if guard else 'png_profile.c'
    out = work / ('guard' if guard else 'profile')
    subprocess.run([*shlex.split(config['CC']), '-std=c11', '-O3', '-I', stock, '-I', (stock/'src').resolve(),
                    '-I', HERE, HERE/source, stock/'libavcodec/libavcodec.a', stock/'libavutil/libavutil.a',
                    archive, *deps, '-o', out], check=True)
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--stock-build', type=Path, required=True)
    p.add_argument('--vive-archive', type=Path, required=True)
    p.add_argument('--inputs', type=Path, required=True, help='Image directory produced by png_timing --preflight')
    p.add_argument('--work', type=Path, required=True)
    p.add_argument('--preflight', action='store_true', help='Check each output byte without collecting times')
    args = p.parse_args()
    work = args.work.resolve()
    work.mkdir(exist_ok=True, parents=True)
    stock, archive = args.stock_build.resolve(), args.vive_archive.resolve()
    probe, guard = (build(stock, archive, work, v) for v in (False, True))
    controls = {}
    with (work/'rows.tsv').open('w') as f:
        samples = csv.writer(f, delimiter='\t', lineterminator='\n')
        samples.writerow(('content','block','position','implementation','stage','iterations','elapsed_ns'))
        for name in CONTENTS:
            packet, raw = inputs(work, args.inputs.resolve(), name)
            verification = subprocess.check_output([guard, packet, raw], text=True)
            mode = ['preflight'] if args.preflight else ['bench', '12', '120', '12']
            output = subprocess.check_output([probe, packet, raw, *mode], text=True)
            controls[name] = [line for line in verification.splitlines() if line.startswith('warm_inflate_replays')]
            for line in output.splitlines():
                if line.startswith('sample\t'):
                    samples.writerow([name, *line.split('\t')[1:]])
                elif line.startswith(('dispatch ', 'preflight ')):
                    controls[name].append(line)
    (work/'controls.json').write_text(json.dumps(controls, indent=2)+'\n')


if __name__ == '__main__':
    main()
