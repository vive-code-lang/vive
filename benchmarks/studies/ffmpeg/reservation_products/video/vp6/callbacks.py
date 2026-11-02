#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Measure named callbacks during complete registered VP6 packet decoding."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parents[2]))
from measure import functions
from reservation_products import studies

REGIONS = {
    'frame_header': 'vp6_parse_header',
    'default_models': 'vp6_default_models_init',
    'vector_models': 'vp6_parse_vector_models',
    'vector_adjustment': 'vp6_parse_vector_adjustment',
    'coefficient_models': 'vp6_parse_coeff_models',
    'coefficient_order': 'vp6_coeff_order_table_init',
    'huffman_tie_comparison': 'vp6_huff_cmp',
    'huffman_tree_construction': 'ff_huff_build_tree',
    'huffman_coefficients': 'vp6_parse_coeff_huffman',
    'range_coded_coefficients': 'vp6_parse_coeff',
    'horizontal_or_vertical_four_tap': 'vp6_filter_hv4',
    'motion_filter_dispatch': 'vp6_filter',
}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--cache', type=Path, default=HERE.parents[5]/'.research-cache/ffmpeg')
    p.add_argument('--input', action='append', default=[], metavar='FILM=PACKET_TAPE')
    p.add_argument('--frames', type=int, default=36)
    p.add_argument('--cpu', type=int, default=0)
    p.add_argument('--regrade', action='append', default=[], type=Path, help='prior measure.py output with profiles/')
    p.add_argument('--artifacts', type=Path, required=True)
    args = p.parse_args()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=True)
    runs = args.regrade
    if not runs:
        if not args.input:
            p.error('Supply --input FILM=PACKET_TAPE or --regrade RUN')
        study = studies()['vp6']
        base = study.output(args.cache.resolve())
        raw = out/'registered'
        command = [sys.executable, HERE/'measure.py', 'instructions', '--cpu', str(args.cpu),
                   '--frames', str(args.frames), '--artifacts', raw, '--profiles', raw/'profiles']
        for arm in study.manifest['arms']:
            command += ['--program', f'{arm}={base/arm/"registered"}']
        for entry in args.input:
            command += ['--input', entry]
        subprocess.run(command, check=True)
        runs = [raw]
    result = {'regions': REGIONS, 'films': {}}
    for raw in runs:
        run = json.loads((raw/'report.json').read_text())
        result['host'] = run['host']
        for name, movie in run['films'].items():
            arms = {}
            for arm in movie['instructions']:
                full = functions(raw/'profiles'/name/(arm+'.callgrind.gz'), run['programs'][arm])
                observed = full['functions']
                arms[arm] = {'guest_ir': full['guest_ir'],
                             'regions': {k: observed.get(v) for k, v in REGIONS.items()},
                             'range_reader_symbols': {k: v for k, v in observed.items() if 'vpx_rac' in k},
                             'named_functions': observed}
            result['films'][name] = {'frames': run['frames'], 'qualification': movie['qualification'],
                                     'arms': arms}
            if name == 'g36' and run['frames'] >= 36:
                for region in ('huffman_tie_comparison', 'huffman_tree_construction',
                               'huffman_coefficients', 'range_coded_coefficients'):
                    if not arms['stock']['regions'][region]['calls']:
                        raise ValueError(f'EA g36 did not exercise {region}')
    (out/'report.json').write_text(json.dumps(result, indent=2)+'\n')
    print(f"{len(result['films'])} registered VP6 callback profiles qualified")


if __name__ == '__main__':
    main()
