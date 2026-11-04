#!/usr/bin/env python3
"""Check literal resource outcomes,instance duties and adapter-event order."""
import argparse
import json
from pathlib import Path
import sys

if not __package__: sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from value_contracts.history_check import qualify as qualify_histories, retain, require
from value_contracts.duties.model import Duties, MUTATIONS

HERE = Path(__file__).resolve().parent
CORPUS = json.loads((HERE/'cases.json').read_text())
FREEZE = 'd3f7c7b60'
HOLDOUT_FREEZE = '3df74314c'
HOLDOUT = json.loads((HERE/'holdouts.json').read_text())
HOLDOUT['shapes'] = CORPUS['shapes'] | HOLDOUT['shapes']
SOURCES = ['tests/value_contracts/__init__.py', 'tests/value_contracts/history_check.py',
           *['tests/value_contracts/duties/'+name for name in ('__init__.py', 'cases.json', 'holdouts.json', 'model.py', 'check.py', 'README.md')],
           'tests/test_duty_contracts.py']


def factory(history, mutation):
    return Duties(history['resources'], mutation)


def qualify():
    base, extra = set(CORPUS['required_mutations']), set(HOLDOUT['required_mutations'])
    require(base | extra == MUTATIONS, 'combined mutation coverage changed')
    baseline = qualify_histories(CORPUS, factory, base, histories=13, checkpoints=56)
    holdouts = qualify_histories(HOLDOUT, factory, extra, histories=3, checkpoints=13)
    return baseline | dict(post_model_holdouts=holdouts | {'freeze_commit': HOLDOUT_FREEZE},
                           total_histories=16, total_checkpoints=69, total_targeted_faults=18)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    if args.report and args.report.exists(): parser.error('report already exists')
    retain(qualify(), corpus_path=HERE/'cases.json', freeze=FREEZE, sources=SOURCES, destination=args.report,
           extra_fixtures=[(HERE/'holdouts.json', HOLDOUT_FREEZE)])
    print('PASS: 56 baseline +13 post-model duty checkpoints;14+4 targeted faults;model only')


if __name__ == '__main__': main()
