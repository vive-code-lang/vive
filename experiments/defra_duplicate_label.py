#!/usr/bin/env python3
"""Go v1.2.0 duplicate-label replay (Linux, Python 3.11+, unshare -Urn).

Use the verified stock releases and pinned port corpus from docs/vive/10-defradb-parity.md:
  python3 -B experiments/defra_duplicate_label.py "$work/defradb_1.2.0_linux_x86_64" \
    "$work/badger-linux-amd64" "$port/ports/defradb/tests/upstream" "$work/fresh-run"

Writes server logs, HTTP exchanges and two closed Badger store copies to fresh-run;
prints the checked receipt to stdout only on success.
"""
import argparse
from functools import cache
import json
from pathlib import Path
from shutil import copytree
from types import SimpleNamespace

from defra_current_postings import ENGINE, INDEX, READER, REVISION, Snapshot, postings, require

from defra_duplicate_history import CORPUS, history, pairs, verified


def physical(reader, out, collection, initial, final):
    stages, active, views = ('first-stop', 'second-stop'), {}, []
    for stage, rows in zip(stages, (initial, final), strict=True):
        snapshot = Snapshot(reader, out / stage)
        # Cache only values actually read by the verifier; reuse the byte observations in controls.
        view = SimpleNamespace(keys=snapshot.keys, value=cache(snapshot.value))
        views.append(view)
        active[stage] = postings(view, collection, pairs(rows))

    first, last = views
    old, = (bytes.fromhex(r['posting_key_hex']) for r in active['first-stop'] if r['doc_id'] == initial[0]['_docID'])
    # Alter the visible keys, a mapped value, or expected roles in memory; never write to the stores.
    missing = SimpleNamespace(keys=first.keys - {old}, value=first.value)
    stale = SimpleNamespace(keys=last.keys | {old}, value=lambda k: first.value(k) if k == old else last.value(k))
    original_ref, sibling_ref = (b's/d/p/' + r['_docID'].encode() for r in initial)
    crossed = SimpleNamespace(keys=last.keys, value=lambda k: last.value(original_ref if k == sibling_ref else k))
    mismatch = 'active posting set differs from logical document roles'
    rejected = []
    for name, altered, expected, message in (
        ('lost-original-shared-key', missing, pairs(initial), mismatch),
        ('duplicated-expected-original-role', first, pairs([initial[0], initial[0]]), mismatch),
        ('extra-copy-of-expected-role', first, pairs([*initial, initial[0]]), mismatch),
        ('stale-original-shared-key', stale, pairs(final), mismatch),
        ('swapped-final-id-roles', last, [(final[0]['label'], final[1]['_docID']),
                                         (final[1]['label'], final[0]['_docID'])], mismatch),
        ('crossed-reverse-docref', crossed, pairs(final), 'reverse DocRef mismatch'),
    ):
        try:
            postings(altered, collection, expected)
        except ValueError as err:
            if str(err) != message:
                raise
            rejected.append(name)
        else:
            raise ValueError(f'failed to reject {name}')
    return active, rejected


def run(engine, reader, corpus, out):
    verified(engine, ENGINE)
    verified(reader, READER)
    route = 'collections/Entries/indexes'  # v1.2.0 http/client_collection.go: NewIndex, ListIndexes

    def create_index(call):
        created = call(route, {'Name': 'by_label', 'Ordered': INDEX['KindDescription']})
        require(created == INDEX, 'unexpected created index')

    def list_index(call):
        catalog, = call(route, method='GET')
        require(catalog['CollectionName'] == 'Entries' and catalog['Description'] == INDEX and
                catalog['Execution']['Subject'] == '1' and catalog['Execution']['Status'] == 3, 'unexpected index listing')
        return catalog

    catalog, exits, fetches, reads = history(
        'go', engine, corpus, out, create_index=create_index, list_index=list_index,
        checkpoint=lambda store, dest: copytree(store / 'data', dest))
    collection = catalog['Execution']['CollectionID']
    active, controls = physical(reader, out, collection.encode(), reads['first-reopen'], reads['second-reopen-ordered'])
    return dict(profile='go-v1.2.0-two-live-documents-one-indexed-label', status='observed',
                release_build='linux_x86_64, go1.26.10, -tags=explorer,telemetry, vcs.modified=true',
                engine_revision=REVISION, engine_sha256=ENGINE, reader_release='v4.9.6', reader_sha256=READER,
                corpus_revision=CORPUS, server_exits=exits,
                index_fetches=fetches, collection_id=collection, sole_index=INDEX,
                reads=reads, physical_scope='latest visible collection-1/index-1 keys; epoch 1 only',
                active_postings=active, rejected_in_memory_controls=controls)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for arg in ('engine', 'badger', 'corpus_directory', 'new_output_directory'):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    print(json.dumps(run(*(path.resolve() for path in vars(args).values())), indent=2))
