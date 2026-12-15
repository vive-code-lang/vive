"""One two-document logical history for the stock Go and Rust duplicate-label experiments."""
from hashlib import file_digest
import json
import sys

CORPUS = '878c07f2efde6d79c19943f4041d1a754576fda6'
CORPUS_FILES = {
    'indexed_reopen_stock.py': '725bce04726875dccc8844a8630f1be6463ae92e83fe69115bf4b1362a96bfd5',
    'http_replication.py': 'c0b69cb9e5ed7c92603cda253262dd4bd3253b5c16312128de0fcb36e940875e',
}
FIELDS = '_docID seq label'


def verified(path, digest):
    with path.open('rb') as stream:
        if file_digest(stream, 'sha256').hexdigest() != digest:
            raise ValueError(f'wrong digest: {path}')


def pairs(rows):
    return [(r['label'], r['_docID']) for r in rows]


def history(engine, binary, corpus, out, *, create_index, list_index, checkpoint):
    for name, digest in CORPUS_FILES.items():
        verified(corpus / name, digest)
    return exercise(engine, binary, corpus, out, create_index=create_index,
                    list_index=list_index, checkpoint=checkpoint)


def exercise(engine, binary, corpus, out, *, create_index, list_index, checkpoint, wrap=None):
    sys.path.insert(0, str(corpus))
    from indexed_reopen_stock import execution_fetches, request, require, server

    if wrap is not None:
        server, request = wrap(server, request)
    out.mkdir()
    store = out / 'store'
    store.mkdir()
    processes, fetches, reads = [], {}, {}

    def lifetime(stage):
        return server(binary, engine, store, out, processes, stage)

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
        row, = query('mutation { add_Entries(input:{seq:%d,label:"shared"}) { %s } }' % (seq, FIELDS), 'add_Entries')
        require(row == dict(_docID=row['_docID'], seq=seq, label='shared') and row['_docID'], 'bad inserted row')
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

    with lifetime('create') as (endpoint, _):
        call('collections', 'type Entries { seq: Int label: String }')
        original = insert(1)
        lookup('pre-index', 'shared', [original], indexed=False)
        create_index(call)
        sibling = insert(2)
        require(sibling['_docID'] != original['_docID'], 'inserts reused a document ID')
        catalog = list_index(call)
        initial = [original, sibling]
        lookup('both-indexed', 'shared', initial)
    checkpoint(store, out / 'first-stop')

    with lifetime('update') as (endpoint, _):
        lookup('first-reopen', 'shared', initial)
        doc_id = json.dumps(original['_docID'])
        selector = f'docID:{doc_id}' if engine == 'go' else f'docIDs:[{doc_id}]'
        updated, = query('mutation { update_Entries(%s,input:{label:"after"}) { %s } }' %
                         (selector, FIELDS), 'update_Entries')
        require(updated == {**original, 'label': 'after'}, 'unexpected updated row')
        final = [updated, sibling]
    checkpoint(store, out / 'second-stop')

    with lifetime('verify') as (endpoint, _):
        lookup('second-reopen-shared', 'shared', [sibling])
        lookup('second-reopen-after', 'after', [updated])
        rows = query('{ Entries(order:{seq:ASC}) { %s } }' % FIELDS, 'Entries')
        require(rows == final, f'wrong final ordered rows: {rows}')
        reads['second-reopen-ordered'] = rows

    exits = [{k: p[k] for k in ('stage', 'signal', 'exit', 'forced')} for p in processes]
    return catalog, exits, fetches, reads
