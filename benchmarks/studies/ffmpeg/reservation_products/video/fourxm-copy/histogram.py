#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Capture every real predictive block and compare the original per-film operation counts."""
import argparse
import csv
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parents[2]), str(HERE.parents[2]/'video')]
from host import host
from reservation_products.video.fourxm.driver import FILMS
from reservation_products.video.fourxm.observe import populations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', type=Path, default=HERE.parents[5]/'.research-cache/ffmpeg')
    parser.add_argument('--input', action='append', default=[], metavar='FILM=PATH')
    parser.add_argument('--film', choices=FILMS, action='append')
    parser.add_argument('--cpu', type=int, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    args = parser.parse_args()
    args.actors = None
    args.film = args.film or list(FILMS)
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=True)
    os.sched_setaffinity(0, {args.cpu})
    expected = json.loads((HERE/'original-histograms.json').read_text())['films']
    _, programs, movies, gold = populations(args, out, ('stock','prior'), 'fourxm-copy')[0]
    result = {}
    for name in args.film:
        movie = movies['version2' if name == 'ifr2' else name]
        packets, frames, size, _, bad = FILMS[name]
        csv_file = out/(name+'.csv')
        command = [programs['prior']/'histogram', movie, 'ifr2' if name == 'ifr2' else 'all', 1,
                   gold/(name+'.raw'), 'ordinary', bad]
        with (out/(name+'.log')).open('wb') as log:
            run = subprocess.run(list(map(str, command)), capture_output=False, stdout=subprocess.PIPE, stderr=log,
                                 env=os.environ|{'FOURXM_COUNT_FILE': str(csv_file)}, check=True, text=True)
        fields = run.stdout.split()
        actual = {k: int(v) for k,v in zip(fields[::2], fields[1::2])}
        if tuple(actual[k] for k in ('packets','frames','pixel_bytes','rejected')) != (packets,frames,size,int(bad>=0)):
            raise ValueError(f'{name} changed a registered output or refusal')
        with csv_file.open() as data:
            shapes = list(csv.DictReader(data))
        counts = {'calls': sum(int(v['calls']) for v in shapes),
                  'copy': sum(int(v['calls']) for v in shapes if v['scale']=='1' and v['dc_nonzero']=='0'),
                  'constant': sum(int(v['calls']) for v in shapes if v['scale']=='0'),
                  'add': sum(int(v['calls']) for v in shapes if v['scale']=='1' and v['dc_nonzero']=='1')}
        if counts != expected[name]:
            raise ValueError(f'{name} changed the original predictive block distribution')
        result[name] = {'operations': counts, 'shapes': shapes, 'packets': packets, 'frames': frames,
                        'pixel_bytes': size, 'rejected': int(bad>=0)}
    report = {'host': host(args.cpu,'clang-18'), 'original': '3683f3e2', 'provider': '28dec4c2', 'films': result}
    (out/'report.json').write_text(json.dumps(report,indent=2)+'\n')
    print(sum(v['operations']['calls'] for v in result.values()), 'registered predictor calls')


if __name__ == '__main__':
    main()
