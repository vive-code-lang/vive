#!/usr/bin/env python3
"""Qualify frozen pin/place histories with explicit failures under python -O."""
import argparse
import json
from pathlib import Path
import sys

if not __package__: sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from value_contracts.history_check import qualify as qualify_histories, retain, require
from value_contracts.pinning.model import Places, MUTATIONS

HERE = Path(__file__).resolve().parent
CORPUS = json.loads((HERE/'cases.json').read_text())
FREEZE = '7cbbb0caf'
HOLDOUT_FREEZE = 'b25405cec'
HOLDOUT = json.loads((HERE/'holdouts.json').read_text())
HOLDOUT['shapes'] = CORPUS['shapes'] | HOLDOUT['shapes']
SOURCES = ['tests/value_contracts/__init__.py', 'tests/value_contracts/history_check.py',
           *['tests/value_contracts/pinning/'+name for name in ('__init__.py', 'cases.json', 'holdouts.json', 'model.py', 'check.py', 'README.md')],
           'tests/test_pinning_contracts.py']


def factory(history, mutation):
    return Places(history['objects'], mutation)


def qualify():
    base = set(CORPUS['required_mutations'])
    extra = set(HOLDOUT['required_mutations'])
    require(base | extra == MUTATIONS, 'combined mutation coverage changed')
    baseline = qualify_histories(CORPUS, factory, base, histories=12, checkpoints=78)
    holdouts = qualify_histories(HOLDOUT, factory, extra, histories=3, checkpoints=19)
    return baseline | dict(post_model_holdouts=holdouts | {'freeze_commit': HOLDOUT_FREEZE},
                           total_histories=15, total_checkpoints=97, total_targeted_faults=14)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    if args.report and args.report.exists(): parser.error('report already exists')
    retain(qualify(), corpus_path=HERE/'cases.json', freeze=FREEZE, sources=SOURCES, destination=args.report,
           extra_fixtures=[(HERE/'holdouts.json', HOLDOUT_FREEZE)])
    print('PASS: 78 baseline +19 post-model pin checkpoints;11+3 targeted faults;model only')


if __name__ == '__main__': main()
