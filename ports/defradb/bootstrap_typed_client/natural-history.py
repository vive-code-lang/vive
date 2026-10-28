"""Replay natural-ID writes and compare cold reads with original Go and Rust frontiers."""
from pathlib import Path
import json
import sys
from tempfile import TemporaryDirectory

from natural_wire import bind_schema, create, exchange, integer, patch


def value(x):
    if x is None:
        return b'\x00'
    if isinstance(x, str):
        return b'\x03' + x.encode()
    return integer(x)


def entries(fields):
    slots = {'name': 0, 'age': 1}
    return [(slots[key], value(x)) for key, x in fields.items()]


def check_block(client, journal, doc, slot, cid, block):
    ok = bytes(2)
    body = bytes.fromhex(block['body'])
    head, *pieces = exchange(client, journal, bytes([1, 22, 0, slot]) + doc,
                             *(bytes([1, 23, 0, slot]) + offset.to_bytes(2, 'big') + doc
                               for offset in range(0, len(body), 128)))
    assert head[:10] == ok + block['height'].to_bytes(8, 'big') and head[46:] == cid.encode()
    assert all(piece[:4] == ok + len(body).to_bytes(2, 'big') for piece in pieces)
    assert b''.join(piece[4:] for piece in pieces) == body
    return head[46:].decode()


def check_capacity(client, journal, schema):
    def named(name):
        return create(*entries({'name': name}))

    ok = bytes(2)
    bound, first, second = exchange(client, journal, schema, named('John'), named('Jane'))
    assert bound == ok and first[:2] == second[:2] == ok and first[2:42] != second[2:42]
    for retired in (False, True):
        if retired:
            assert exchange(client, journal, bytes([1, 25]) + first[2:42]) == [ok]
        saved = journal.read_bytes()
        refusal, survivor = exchange(client, journal, named('Lee'), bytes([1, 19, 0]) + second[2:42])
        assert refusal == b'\0\x13' and survivor == ok + value('Jane')
        assert journal.read_bytes() == saved


def replay(client, data, root):
    ok = bytes(2)
    schema = bind_schema(data['version'], (3, 'name'), (1, 'age'))
    observed = set()
    states = rust_matches = 0
    for case in data['cases']:
        journal = root / (case['store'] + '-' + case['case'])
        doc = case['document'].encode()
        first = case['stages'][0]
        fields = {k: first['values'][k] for k in ('name', 'age') if k in first['go']['fields']}
        assert exchange(client, journal, schema, create(*entries(fields))) == [ok, ok + doc + first['go']['head'].encode()]
        for stage in case['stages']:
            if stage['patch'] is not None:
                assert exchange(client, journal, patch(doc, *entries(stage['patch']))) == [ok]
            frontier = stage['go']
            saved = journal.read_bytes()
            points = exchange(client, journal, *(bytes([1, 19, slot]) + doc for slot in (0, 1)))
            for slot, key in enumerate(('name', 'age')):
                cid = frontier['fields'].get(key)
                assert points[slot] == (ok + value(stage['values'][key]) if cid else b'\0\x09')
                if cid:
                    check_block(client, journal, doc, slot, cid, data['blocks'][cid])
                    observed.add(cid)
            head = frontier['head']
            actual = check_block(client, journal, doc, 2, head, data['blocks'][head])
            observed.add(head)
            states += 1
            rust_matches += actual == stage['rust']['head']
            assert journal.read_bytes() == saved
    for i, tomb in enumerate(data['tombstones']):
        journal = root / f'delete-{i}'
        _, created = exchange(client, journal, schema, create(*entries({'name': 'John', 'age': 27})))
        doc = created[2:42]
        for change in tomb['patches']:
            assert exchange(client, journal, patch(doc, *entries(change))) == [ok]
        head, = exchange(client, journal, bytes([1, 22, 0, 2]) + doc)
        assert head[46:] == tomb['previous'].encode()
        assert exchange(client, journal, bytes([1, 25]) + doc) == [ok]
        assert exchange(client, journal, bytes([1, 19, 0]) + doc) == [b'\0\x07']
        check_block(client, journal, doc, 2, tomb['head'], tomb)
    check_capacity(client, root / 'two-identities', schema)
    print(f'{states} Go frontiers, {rust_matches} matching Rust frontiers, {len(observed)} original blocks and '
          f'{len(data["tombstones"])} tombstones matched.')


if __name__ == '__main__':
    witnesses = json.loads(Path(__file__).with_suffix('.json').read_text())
    with TemporaryDirectory() as directory:
        replay(Path(sys.argv[1]).resolve(), witnesses, Path(directory))
