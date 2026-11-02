#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Capture the native FFmpeg vector search inputs and answers from six complete packet tapes."""
import argparse
import json
import os
from pathlib import Path
import random
import struct
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from reservation_products.video.build import compile_unit, link, recipe


def packet_count(path):
    tape = path.read_bytes()
    extra, = struct.unpack_from('<I', tape, 12)
    cursor = 16 + extra
    count = 0
    while cursor < len(tape):
        size, = struct.unpack_from('<I', tape, cursor)
        cursor += 8 + size
        count += 1
    if cursor != len(tape):
        raise ValueError(f'incomplete packet tape {path}')
    return count


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', required=True, type=Path)
    parser.add_argument('--ffmpeg-source', required=True, type=Path)
    parser.add_argument('--inputs', required=True, type=Path, help='JSON map from film to registered packet tape')
    parser.add_argument('--artifacts', required=True, type=Path)
    args = parser.parse_args()
    root = args.artifacts.resolve()
    root.mkdir(parents=True, exist_ok=True)
    build = args.cache.resolve() / 'historical/video-vp56-vector-base/build'
    stock = args.cache.resolve() / 'historical/reservation-products/vp56-vector/stock'
    upstream = args.ffmpeg_source.resolve()
    source = (upstream / 'libavcodec/vp56.c').read_text()
    start = source.index('static int vp56_get_vectors_predictors(')
    end = source.index('\n}', start) + 2
    original = source[start:end]
    captured = original.replace('    int nb_pred = 0;', '    int previous_rank = s->vector_candidate_pos;\n    int nb_pred = 0;')
    captured = captured.replace('    return nb_pred+1;', '    record_predictor(s,row,col,ref_frame,previous_rank,nb_pred+1);\n    return nb_pred+1;')
    unit = root / 'vp56.c'
    unit.write_text(source[:start] + (HERE/'capture.c').read_text() + '\n' + captured + source[end:])
    member = root / 'vp56.o'
    compile_unit(build, upstream, 'vp56', unit, member, [])
    program = root / 'capture'
    link(build, recipe(build, 'ffmpeg_g', 'libavcodec/libavcodec.a'), [member], [], program, stock/'registered.o')
    records = {1: [], 2: []}
    layout = None
    summary = {}
    for name, filename in json.loads(args.inputs.read_text()).items():
        tape = Path(filename)
        raw = root / (name + '.neighbors')
        frames = packet_count(tape)
        command = [program, 'decode', tape, '0', '0', str(frames), '-1']
        result = subprocess.run(command, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
                                env={**os.environ, 'VIVE_VECTOR_CAPTURE': str(raw)}, check=True)
        if not any(f'frames={frames} errors=0 terminal=0' in line and line.endswith('changed=0')
                   for line in result.stderr.decode().splitlines()):
            raise ValueError(f'{name} did not decode the complete film and preserve retained storage')
        header, *rows = raw.read_text().splitlines()
        if layout is not None and header != layout:
            raise ValueError(f'{name} changed the macroblock layout')
        layout = header
        for row in rows:
            records[int(row.split()[4])].append(name + ' ' + row)
        summary[name] = {'frames': frames, 'captured': len(rows)}
    rng = random.Random(8911)
    selected = [row for ref in (1, 2) for row in rng.sample(records[ref], 64)]
    (root/'vp56-vectors.tsv').write_text(layout+'\n'+'\n'.join(selected)+'\n')
    (root/'capture.json').write_text(json.dumps(summary,indent=2)+'\n')


if __name__ == '__main__':
    main()
