"""Replay full frame ownership observations, including clone and submit failure."""
import argparse
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from reservation_products import studies


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--cache', type=Path, default=os.environ.get('VIVE_FFMPEG_CACHE'))
    parser.add_argument('--origin', choices=('official', 'git'), default='official')
    parser.add_argument('--arm', action='append', choices=('stock', 'base', 'release', 'reserve'))
    parser.add_argument('--all', action='store_true', help='exercise all 165 recorded graph cases per arm')
    parser.add_argument('--artifacts', type=Path)
    args = parser.parse_args()
    if args.cache is None:
        parser.error('pass --cache or set VIVE_FFMPEG_CACHE to the prepared products')
    study = studies()['shuffleframes']
    expected = json.loads(gzip.decompress((HERE / 'ownership.json.gz').read_bytes()))
    counts = {}
    for arm in args.arm or ('stock', 'base', 'release', 'reserve'):
        product = f'{args.origin}-{arm}'
        executable = study.output(args.cache) / study.manifest['arms'][product + '-owners']
        checked = 0
        for index in expected['products'][product]:
            case = expected['cases'][index]
            if args.all or case['case'] in expected['default_cases']:
                run = subprocess.run([executable, *map(str, case['case'])], capture_output=True, text=True)
                if (run.returncode, run.stdout.splitlines()) != (case['rc'], case['wire']):
                    raise SystemExit(f"{product} failed ownership observation {case['case']}: {run.stderr.strip()}")
                checked += 1
        counts[arm] = checked
    result = json.dumps({'study': study.id, 'origin': args.origin, 'complete_ownership_traces': counts}, indent=2) + '\n'
    if args.artifacts:
        args.artifacts.mkdir(parents=True, exist_ok=True)
        (args.artifacts / 'ownership.json').write_text(result)
    print(result, end='')


if __name__ == '__main__':
    main()
