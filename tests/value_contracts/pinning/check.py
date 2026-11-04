#!/usr/bin/env python3
"""Qualify frozen pin/place histories with explicit failures under python -O."""
import argparse
import json
from pathlib import Path
import sys

if not __package__: sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from value_contracts.history_check import qualify as qualify_histories, retain
from value_contracts.pinning.model import Places, MUTATIONS

HERE = Path(__file__).resolve().parent
CORPUS = json.loads((HERE/'cases.json').read_text())
FREEZE = '7cbbb0caf'
SOURCES = ['tests/value_contracts/__init__.py', 'tests/value_contracts/history_check.py',
           *['tests/value_contracts/pinning/'+name for name in ('__init__.py', 'cases.json', 'model.py', 'check.py', 'README.md')],
           'tests/test_pinning_contracts.py']


def factory(history, mutation):
    return Places(history['objects'], mutation)


def qualify():
    return qualify_histories(CORPUS, factory, MUTATIONS, histories=12, checkpoints=78)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--report', type=Path)
    args = parser.parse_args()
    if args.report and args.report.exists(): parser.error('report already exists')
    retain(qualify(), corpus_path=HERE/'cases.json', freeze=FREEZE, sources=SOURCES, destination=args.report)
    print('PASS: 12 pin/handle histories,78 checkpoints,11 targeted faults;model only')


if __name__ == '__main__': main()
