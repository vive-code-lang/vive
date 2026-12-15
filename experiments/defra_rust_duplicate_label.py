#!/usr/bin/env python3
"""Rust v0.20.0 duplicate-label reopen (Linux x86-64, Python 3.11+).

Use the release and pinned port corpus from docs/vive/10-defradb-parity.md:
  python3 -B experiments/defra_rust_duplicate_label.py "$work/defra" \
    "$port/ports/defradb/tests/upstream" "$work/fresh-rust-run"

Retains both closed Regolith stores, complete server-dump observer receipts,
HTTP exchanges and server logs in the fresh directory. Prints JSON on success.
"""
import argparse
import json
from pathlib import Path
from shutil import copytree

from defra_duplicate_history import CORPUS, history, pairs, verified

ENGINE = 'c86682aa7c65bfca1759279159d24717264f479d187d56574a01a1c2b4b0ac99'
REVISION = '27342659b06960e3a3f86c2c8117aa86755e0198'
OBSERVER = 'cd4ecd473efcfe5cc6164916df2403ab1a0bfbe501998bd2fd6ade54f1235f4e'
# router/traits.rs skips id and collection_id in the HTTP representation. The dump checks the namespace.
INDEX = dict(name='by_label', collection='Entries', fields=[dict(name='label', direction='ASC')],
             unique=False, kind={'Kind': 0, 'KindDescription': {'Unique': False}})


def create_index(call):
    # crates/http/src/handlers/index/rust_api.rs at REVISION
    from indexed_reopen_stock import require
    created = call('index', {'name': 'by_label', 'collection': 'Entries', 'fields': ['label'], 'unique': False})
    require(created == INDEX, f'unexpected created index: {created}')


def list_index(call):
    from indexed_reopen_stock import require
    catalog = call('index?collection=Entries', method='GET')
    require(catalog == [INDEX], f'unexpected sole index: {catalog}')
    return catalog[0]


def physical(engine, out, initial, final, *, logs=None):
    from indexed_reopen_stock import posting_pairs, require
    from rust_index_postings import INDEX_PREFIX, REVERSE_PREFIX, active_postings, observe

    def roles_match(receipt, rows):
        return posting_pairs(receipt) == sorted(pairs(rows))

    checked, dumps = {}, {}
    for stage, rows in [('first-stop', initial), ('second-stop', final)]:
        receipt = observe(engine, out / stage)
        ((logs or out) / f'{stage}-observer.json').write_text(json.dumps(receipt, indent=2) + '\n')
        require('failure' not in receipt and receipt['dump']['exit'] == 0, f'{stage}: {receipt.get("failure")}')
        require(roles_match(receipt, rows), f'{stage}: wrong persisted roles')
        lines = receipt['dump']['stdout'].split('\n')
        keys = [line for line in lines if line.startswith(INDEX_PREFIX)]
        checked[stage] = dict(dump_exit=receipt['dump']['exit'], active=receipt['active'], posting_lines=keys,
                              reverse_mapping_lines=[line for line in lines if line.startswith(REVERSE_PREFIX)])
        dumps[stage] = lines

    first, last = dumps['first-stop'], dumps['second-stop']
    # The pinned parser emits one row per posting line in dump order. Both roles passed above.
    first_stop = checked['first-stop']
    by_id = {r['id']: key for r, key in zip(first_stop['active'], first_stop['posting_lines'], strict=True)}
    original_id, sibling_id = (r['_docID'] for r in initial)
    old, sibling = by_id[original_id], by_id[sibling_id]
    crossed = [line.replace(original_id, sibling_id) if original_id in line else line.replace(sibling_id, original_id)
               for line in checked['second-stop']['reverse_mapping_lines']]
    rejected = []
    for name, lines, expected in (
        ('lost-original-shared-key', [line for line in first if line != old], initial),
        ('duplicated-sibling-instead-of-original', [sibling if line == old else line for line in first], initial),
        ('extra-copy-of-sibling-key', [*first, sibling], initial),
        ('stale-original-shared-key', [*last, old], final),
        ('crossed-final-reverse-mapping', [line for line in last if not line.startswith(REVERSE_PREFIX)] + crossed, final),
    ):
        # Alter the captured rendering, not the stores; rerun the actual pinned decoder.
        altered = dict(index='by_label', active=active_postings('\n'.join(lines)))
        require(not roles_match(altered, expected), f'failed to reject {name}')
        rejected.append(name)
    return checked, rejected


def run(engine, corpus, out):
    verified(engine, ENGINE)
    verified(corpus / 'rust_index_postings.py', OBSERVER)
    catalog, exits, fetches, reads = history(
        'rust', engine, corpus, out, create_index=create_index, list_index=list_index,
        checkpoint=lambda store, dest: copytree(store / 'data', dest / 'data'))
    active, rejected = physical(engine, out, reads['first-reopen'], reads['second-reopen-ordered'])
    return dict(profile='rust-v0.20.0-two-live-documents-one-indexed-label', status='observed',
                engine_revision=REVISION, engine_sha256=ENGINE, source_state='unknown', build_flags='unknown',
                corpus_revision=CORPUS, observer_sha256=OBSERVER, server_exits=exits,
                index_fetches=fetches, sole_index=catalog, reads=reads,
                physical_scope='visible rendered Regolith collection-1/index-1 keys and reverse document keys',
                closed_store_observations=active, rejected_in_memory_controls=rejected)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for arg in ('engine', 'corpus_directory', 'new_output_directory'):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    print(json.dumps(run(*(path.resolve() for path in vars(args).values())), indent=2))
