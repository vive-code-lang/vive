"""Check the logical and physical role observations in two saved duplicate-label receipts."""
import argparse
import json
from pathlib import Path


# (creation sequence, label). Only the explicit final order query promises row order.
FIRST = [(1, 'shared'), (2, 'shared')]
LAST = [(1, 'after'), (2, 'shared')]
STAGES = {'pre-index': FIRST[:1], 'both-indexed': FIRST, 'first-reopen': FIRST,
          'second-reopen-shared': LAST[1:], 'second-reopen-after': LAST[:1],
          'second-reopen-ordered': LAST}


def check(report, engine):
    def require(condition, context):
        if not condition:
            raise ValueError(f'{engine}: {context}')

    require(report['status'] == 'observed', 'incomplete observation')
    reads = report['reads']
    require(reads.keys() == STAGES.keys(), 'unexpected read stages')
    ids = {row['_docID']: row['seq'] for row in reads['both-indexed']}
    require(len(ids) == 2 and all(isinstance(i, str) and i for i in ids), 'two distinct creation IDs required')
    for stage, expected in STAGES.items():
        rows = reads[stage]
        require(all(type(r['seq']) is int and ids.get(r['_docID']) == r['seq'] for r in rows),
                f'{stage}: creation identity changed')
        actual = [(r['seq'], r['label']) for r in rows]
        require((actual if stage == 'second-reopen-ordered' else sorted(actual)) == expected,
                f'{stage}: unexpected roles, multiplicity or order')

    stops = ('first-stop', 'second-stop')
    if engine == 'go':
        observations = report['active_postings']
        key = 'doc_id'
    else:
        observations = report['closed_store_observations']
        key = 'id'
    require(set(observations) == set(stops), 'unexpected closed-store stages')
    for stop, expected in zip(stops, (FIRST, LAST)):
        physical = observations[stop]
        if engine == 'rust':
            require(physical['dump_exit'] == 0, f'{stop}: unsuccessful dump')
            physical = physical['active']
        require(all(r[key] in ids for r in physical), f'{stop}: unknown physical document ID')
        require(sorted((ids[r[key]], r['label']) for r in physical) == expected,
                f'{stop}: wrong persisted roles or multiplicity')


def compare(go, rust):
    if not go['corpus_revision'] or go['corpus_revision'] != rust['corpus_revision']:
        raise ValueError('different or absent corpus revision')
    check(go, 'go')
    check(rust, 'rust')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('go_receipt', type=Path)
    parser.add_argument('rust_receipt', type=Path)
    args = parser.parse_args()
    try:
        compare(json.loads(args.go_receipt.read_bytes()), json.loads(args.rust_receipt.read_bytes()))
    except (OSError, ValueError, TypeError, KeyError) as error:
        parser.exit(1, f'comparison failed: {error}\n')
    print('Matched creation roles in 6 reads and 2 closed stores per engine (saved observations only).')
