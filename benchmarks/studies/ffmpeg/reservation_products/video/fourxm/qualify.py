#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Qualify the two restored R41 SDKs against their original full resident, file and stdin outputs."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from reservation_products import studies
from reservation_products.video.fourxm.driver import FILMS, jobs, whole
from run import Products



def public(actors, cache, out):
    work = out/'inputs'
    work.mkdir(parents=True, exist_ok=True)
    media = {name: actors/(name+'.4xm') for name in FILMS if name != 'ifr2'}
    products = Products(cache.resolve(), {}, media, None, all_jobs=True)
    rows = jobs(studies()['fourxm'], products, work)
    for name in FILMS:
        if (work/(name+'.raw')).read_bytes() != (actors/'git/gold'/(name+'.raw')).read_bytes():
            raise ValueError(f'The rebuilt independent reference changed {name}')
    receipts = {}
    for row in rows:
        arms = {}
        for arm, command in row.commands.items():
            source = row.stdin_files[arm].read_bytes() if row.stdin_files else None
            run = subprocess.run(list(map(str, command)), input=source, capture_output=True, check=True)
            output = out/'observed.out'
            output.write_bytes(run.stdout)
            arms[arm] = row.observe(output)
        if any(value != arms['stock'] for value in arms.values()):
            raise ValueError(f'4XM source products differ for {row.name}')
        receipts[row.name] = arms
    (out/'qualification.json').write_text(json.dumps(receipts, indent=2)+'\n')
    print(sum(len(arms) for arms in receipts.values()), 'source-built actor observations')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--actors', type=Path, required=True)
    parser.add_argument('--artifacts', type=Path, required=True)
    parser.add_argument('--cache', type=Path, help='qualify rebuilt public products against the restored pixel receipts')
    args = parser.parse_args()
    actors = args.actors.resolve()
    out = args.artifacts.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.cache:
        public(actors, args.cache, out)
        return
    receipts = {}
    for origin in ('git', 'official'):
        for arm in ('stock', 'predict', 'guard', 'intra'):
            programs = actors/origin/arm
            records = {}
            for name, (packets, frames, size, fmt, bad_index) in FILMS.items():
                movie = actors/(('version2' if name == 'ifr2' else name)+'.4xm')
                gold = actors/origin/'gold'/(name+'.raw')
                cmd = [programs/'resident', movie, 'ifr2' if name == 'ifr2' else 'all',
                       '1', gold, 'ordinary', str(bad_index)]
                result = subprocess.run(cmd, capture_output=True, check=True)
                fields = result.stdout.split()
                observed = dict(zip([k.decode() for k in fields[::2]], map(int, fields[1::2])))
                expected = {'packets': packets, 'frames': frames, 'pixel_bytes': size,
                            'rejected': int(bad_index >= 0)}
                if any(observed[k] != v for k, v in expected.items()):
                    raise ValueError(f'{origin}/{arm}/{name} returned {observed}')
                records[name+'/resident'] = expected
                if name != 'ifr2':
                    pixels = gold.read_bytes()
                    for mode in ('file', 'stdin'):
                        src = movie if mode == 'file' else 'pipe:0'
                        cmd = list(map(str, whole(programs/'ffmpeg', src, fmt)))
                        result = subprocess.run(cmd, input=movie.read_bytes() if mode == 'stdin' else None,
                                                capture_output=True, check=True)
                        if result.stdout != pixels:
                            raise ValueError(f'{origin}/{arm}/{name}/{mode} changed decoded pixels')
                        records[name+'/'+mode] = {'complete_pixel_bytes': len(result.stdout)}
            receipts[origin+'/'+arm] = records
    (out/'qualification.json').write_text(json.dumps(receipts, indent=2)+'\n')
    print(sum(len(v) for v in receipts.values()), 'complete restored actor observations')


if __name__ == '__main__':
    main()
