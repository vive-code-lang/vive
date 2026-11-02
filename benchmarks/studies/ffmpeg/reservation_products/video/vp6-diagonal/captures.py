#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Capture actual FFmpeg VP6DSP input blocks, pitch, weights and all 64 output pixels."""
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from reservation_products.video.build import compile_unit, link, recipe

TRACE = struct.Struct('<iii4h4h121s64s')
BLOCK = struct.Struct('<i4h4h121s64s')
FILMS = ('alpha', 'ea-second', 'flash')


def filtered(samples, taps):
    return max(0, min(255, (sum(s*w for s, w in zip(samples, taps)) + 64) >> 7))


def output_block(record):
    _, _, _, *fields = record
    h, v, source = fields[:4], fields[4:8], fields[8]
    rows = [[filtered(source[11*y+x:11*y+x+4], h) for x in range(8)] for y in range(11)]
    return bytes(filtered([rows[y+k][x] for k in range(4)], v) for y in range(8) for x in range(8))


def write_corpus(traces, output):
    selected = []
    census = {}
    for name in sorted(traces):
        rows = list(TRACE.iter_unpack(traces[name].read_bytes()))
        if any(output_block(r) != r[-1] for r in rows):
            raise ValueError(f'{name} differs from the independent two-pass four-tap calculation')
        count = min(48, len(rows))
        indices = [i*len(rows)//count for i in range(count)]
        census[name] = {'calls': len(rows), 'selected_indices': indices,
                        'signed_pitches': dict(Counter(r[1] for r in rows)),
                        'dispatch': dict(Counter(r[0] for r in rows)),
                        'intersections': sum(r[2] != 0 for r in rows)}
        for i in indices:
            implementation, stride, intersects, *fields = rows[i]
            if intersects:
                raise ValueError('The selected checked source and output views intersect')
            selected.append(BLOCK.pack(stride, *fields))
    if not selected:
        raise ValueError('The decoder did not call the diagonal filter')
    (output/'blocks.bin').write_bytes(b'V6D1' + struct.pack('<I', len(selected)) + b''.join(selected))
    return {'films': census, 'selected_calls': len(selected), 'output_bytes_per_call': 64}


def original(root, output):
    traces = {}
    for film in FILMS:
        case = film+'-file-n36-s0-f-1-e0'
        first = root/'motions/git/auto'/case/'prior/trace'
        if not first.exists():
            continue
        rows = list(TRACE.iter_unpack(first.read_bytes()))
        for origin in ('git', 'official'):
            for mode in ('auto', 'scalar'):
                for arm in ('prior', 'checked'):
                    data = root/'motions'/origin/mode/case/arm/'trace'
                    paired = list(TRACE.iter_unpack(data.read_bytes()))
                    if [r[1:] for r in paired] != [r[1:] for r in rows]:
                        raise ValueError(f'{origin}/{mode}/{film}/{arm} changes a callback operand or output')
                    if any(r[0] != (1 if mode == 'auto' else 0) for r in paired):
                        raise ValueError(f'{origin}/{mode}/{film}/{arm} changes the retained dispatch')
        traces[film] = first
    return write_corpus(traces, output)


def capture(args, output):
    upstream = args.ffmpeg_source.resolve()
    cache = args.cache.resolve()/'historical'
    stock = cache/'reservation-products/vp6-diagonal/stock'
    build = args.ffmpeg_build.resolve()
    text = (upstream/'libavcodec/vp6dsp.c').read_text()
    start = text.index('av_cold void ff_vp6dsp_init(')
    end = text.index('\n}', start)
    unit = output/'vp6dsp.c'
    unit.write_text(text[:start] + (HERE/'trace.c').read_text() + '\n' + text[start:end] +
                    '\n    observe_dispatch(s);' + text[end:])
    obj = output/'vp6dsp-capture.o'
    compile_unit(build, upstream, 'vp6dsp', unit, obj, [])
    exe = output/'capture'
    link(build, recipe(build, 'ffmpeg_g', 'libavcodec/libavcodec.a'), [obj], [], exe,
         stock/'registered.o')
    traces = {}
    for spec in args.input:
        name, path = spec.split('=', 1)
        tape = Path(path).resolve()
        trace = output/(name+'.trace')
        trace.write_bytes(b'')
        argv = ['decode', tape, '0', '0', str(args.frames), '-1']
        reference = subprocess.check_output([stock/'registered', *argv], stderr=subprocess.DEVNULL)
        actual = subprocess.run([exe, *argv], check=True, capture_output=True,
                                env={**os.environ, 'VP6_DIAG_TRACE': str(trace)})
        if actual.stdout != reference:
            raise ValueError(f'{name} changes decoded pixels under the capture hook')
        traces[name] = trace
    return write_corpus(traces, output)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--original', type=Path, help='restored historical archive with motions/ traces')
    p.add_argument('--cache', type=Path)
    p.add_argument('--ffmpeg-source', type=Path)
    p.add_argument('--ffmpeg-build', type=Path)
    p.add_argument('--input', action='append', default=[], metavar='FILM=PACKET_TAPE')
    p.add_argument('--frames', type=int, default=36)
    p.add_argument('--artifacts', type=Path, required=True)
    a = p.parse_args()
    out = a.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=True)
    report = original(a.original, out) if a.original else capture(a, out)
    (out/'capture.json').write_text(json.dumps(report, indent=2)+'\n')
    print(f"{report['selected_calls']} VP6 diagonal callback records qualified")


if __name__ == '__main__':
    main()
