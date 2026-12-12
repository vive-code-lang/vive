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
from hashlib import file_digest
import json
from pathlib import Path
from shutil import copytree
import sys
from types import SimpleNamespace

from defra_current_postings import ENGINE, INDEX, READER, REVISION, Snapshot, postings, require

CORPUS = '878c07f2efde6d79c19943f4041d1a754576fda6'
CORPUS_FILES = {
    'indexed_reopen_stock.py': '725bce04726875dccc8844a8630f1be6463ae92e83fe69115bf4b1362a96bfd5',
    'http_replication.py': 'c0b69cb9e5ed7c92603cda253262dd4bd3253b5c16312128de0fcb36e940875e',
}
FIELDS = '_docID seq label'


def verified(path, digest):
    with path.open('rb') as stream:
        require(file_digest(stream, 'sha256').hexdigest() == digest, f'wrong digest: {path}')


def pairs(rows):
    return [(r['label'], r['_docID']) for r in rows]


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
    for name, digest in CORPUS_FILES.items():
        verified(corpus / name, digest)
    sys.path.insert(0, str(corpus))
    from indexed_reopen_stock import execution_fetches, request, server

    out.mkdir()
    store = out / 'store'
    store.mkdir()
    processes, fetches, reads = [], {}, {}

    def lifetime(stage):
        return server(engine, 'go', store, out, processes, stage)

    def call(route, body=None, *, method='POST'):
        response = request(endpoint, route, body, method=method)
        with (out / 'http.jsonl').open('a') as log:
            print(json.dumps(dict(method=method, route=route, request=body, response=response)), file=log)
        return response

    def query(text, field):
        body = call('graphql', {'query': text})
        require(not body.get('errors') and isinstance(body['data'][field], list), f'bad response: {body}')
        return body['data'][field]

    def insert(seq):
        label = 'shared'
        row, = query('mutation { add_Entries(input:{seq:%d,label:"shared"}) { %s } }' % (seq, FIELDS), 'add_Entries')
        require(row == dict(_docID=row['_docID'], seq=seq, label=label) and row['_docID'], 'bad inserted row')
        return row

    def lookup(stage, label, expected, *, indexed=True):
        text = '{ Entries(filter:{label:{_eq:%s}}) { %s } }' % (json.dumps(label), FIELDS)
        # Equality has no contractual order. Preserve multiplicity; check ordering separately below.
        rows = sorted(query(text, 'Entries'), key=lambda r: r['seq'])
        require(rows == expected, f'{stage}: wrong rows: {rows}')
        reads[stage] = rows
        n = execution_fetches(call('graphql', {'query': 'query @explain(type: execute) ' + text}))
        require(n == (len(expected) if indexed else 0), f'{stage}: wrong index fetches: {n}')
        fetches[stage] = n

    route = 'collections/Entries/indexes'  # v1.2.0 http/client_collection.go: NewIndex, ListIndexes
    with lifetime('create') as (endpoint, _):
        call('collections', 'type Entries { seq: Int label: String }')
        original = insert(1)
        lookup('pre-index', 'shared', [original], indexed=False)
        created = call(route, {'Name': 'by_label', 'Ordered': INDEX['KindDescription']})
        require(created == INDEX, 'unexpected created index')
        sibling = insert(2)
        require(sibling['_docID'] != original['_docID'], 'inserts reused a document ID')
        catalog, = call(route, method='GET')
        require(catalog['CollectionName'] == 'Entries' and catalog['Description'] == INDEX and
                catalog['Execution']['Subject'] == '1' and catalog['Execution']['Status'] == 3, 'unexpected index listing')
        initial = [original, sibling]
        lookup('both-indexed', 'shared', initial)
    copytree(store / 'data', out / 'first-stop')

    with lifetime('update') as (endpoint, _):
        lookup('first-reopen', 'shared', initial)
        updated, = query('mutation { update_Entries(docID:%s,input:{label:"after"}) { %s } }' %
                         (json.dumps(original['_docID']), FIELDS), 'update_Entries')
        require(updated == {**original, 'label': 'after'}, 'unexpected updated row')
        final = [updated, sibling]
    copytree(store / 'data', out / 'second-stop')

    with lifetime('verify') as (endpoint, _):
        lookup('second-reopen-shared', 'shared', [sibling])
        lookup('second-reopen-after', 'after', [updated])
        rows = query('{ Entries(order:{seq:ASC}) { %s } }' % FIELDS, 'Entries')
        require(rows == final, f'wrong final ordered rows: {rows}')
        reads['second-reopen-ordered'] = rows

    collection = catalog['Execution']['CollectionID']
    active, controls = physical(reader, out, collection.encode(), initial, final)
    return dict(profile='go-v1.2.0-two-live-documents-one-indexed-label', status='observed',
                release_build='linux_x86_64, go1.26.10, -tags=explorer,telemetry, vcs.modified=true',
                engine_revision=REVISION, engine_sha256=ENGINE, reader_release='v4.9.6', reader_sha256=READER,
                corpus_revision=CORPUS, server_exits=[{k: p[k] for k in ('stage', 'signal', 'exit', 'forced')}
                                                    for p in processes],
                index_fetches=fetches, collection_id=collection, sole_index=INDEX,
                reads=reads, physical_scope='latest visible collection-1/index-1 keys; epoch 1 only',
                active_postings=active, rejected_in_memory_controls=controls)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for arg in ('engine', 'badger', 'corpus_directory', 'new_output_directory'):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    print(json.dumps(run(*(path.resolve() for path in vars(args).values())), indent=2))
