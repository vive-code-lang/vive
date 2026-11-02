"""Measure the same keep operation with the pre- and post-unification compiler and library."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import MARKER, READER, ROOT, module, prepare, stage
from run import observe

REVISIONS = {'before': 'b5df8260c36f9208b1617c1a51c9fc84aace0bed',
             'after': 'c6014b6e7f871be52ec9aa92c9cd40fdcb63eabd'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--repo', type=Path, default=ROOT)
    parser.add_argument('--cache', required=True, type=Path)
    parser.add_argument('--artifacts', type=Path)
    parser.add_argument('--stage-only', action='store_true')
    parser.add_argument('--lake', default='lake')
    parser.add_argument('--jobs', type=int, default=8)
    args = parser.parse_args()
    out = (args.artifacts or args.cache / 'keep-report').resolve()
    records = []
    for role, revision in REVISIONS.items():
        cache = args.cache.resolve() / role
        if args.stage_only:
            stage(cache, args.repo, revision, revision)
            continue
        _, source, products = prepare(cache, args.repo, args.lake, revision, revision)
        reader = module('map_filter_ir_reader', source / READER)
        dumps = out / role
        dumps.mkdir(parents=True, exist_ok=True)
        jobs = list(product(('word', 'owner'), (4096, 65536), (0, 1), (0,), ('vive', 'clang'), ('whole', 'filter')))
        with ThreadPoolExecutor(args.jobs) as pool:
            samples = list(pool.map(lambda job: observe(products, reader, dumps, job), jobs))
        for whole, marked in zip(samples[::2], samples[1::2]):
            if whole['edges'][MARKER] != marked['Ir']:
                raise ValueError((role, whole, marked))
        records.extend(dict(issuer=role, revision=revision, **row) for row in samples)
    if not args.stage_only:
        (out/'report.json').write_text(json.dumps(records, indent=2)+'\n')
        print(f'{len(records)} source-built current marked and whole observations')


if __name__ == '__main__':
    main()
