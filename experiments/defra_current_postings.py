#!/usr/bin/env python3
"""Check both closed-store copies of the Go v1.2.0 Entries replay. Linux/Python 3.11+."""
import argparse
from hashlib import file_digest
import json
from pathlib import Path
import re
import subprocess


READER = 'ad2667263393fa7d5cb112e795a1c32daf146ebd1ec770d33089768db3f10ced'
ENGINE = 'b8ee87e06f98101561914ce4dc2654d0ac6aa7b7d158f3a26200e8f0dc8d3f50'
REVISION = 'e152b5cab59d80c3e199a38de8231ff64cc35b2a'
FIELDS = [{'Name': 'label', 'Descending': False}]
INDEX = {'Name': 'by_label', 'ID': 1, 'Fields': FIELDS, 'Kind': 0,
         'KindDescription': {'Unique': False, 'Fields': FIELDS}, 'Unique': False}
# Narrow to this release and fixture: encoded collection 1, index 1, then epoch, field and doc short ID.
PREFIX = b'd/\x89/\x89/'
ENTRY = re.compile(rb'\x89/\x06([a-z]+)\x00\x01/([\x89\x8a])')


def require(ok, message):
    if not ok:
        raise ValueError(message)


class Snapshot:
    def __init__(self, reader, directory):
        self.command = ['unshare', '-Urn', str(reader), 'info', '--read-only', '--dir', str(directory)]
        self.keys = set()
        output = self.info('--show-keys')
        for line in output.splitlines():
            if line.startswith('Key: '):
                key = bytes.fromhex(line.split('\t', 1)[0][5:])
                require(key not in self.keys, 'duplicate active key')
                self.keys.add(key)
        (count,) = re.findall(r'^Total Number of keys: (\d+)$', output, re.M)
        require(len(self.keys) == int(count), 'incomplete active key listing')

    def info(self, *args):
        # The release tool starts a debug HTTP listener. Keep it in a private network namespace.
        return subprocess.run([*self.command, *args], check=True, capture_output=True,
                              text=True, timeout=15).stdout

    def value(self, key):
        require(key in self.keys, f'missing active key {key.hex()}')
        output = self.info('--lookup', key.hex())
        require(re.findall(r'^Key: ([a-f0-9]+)\t', output, re.M) == [key.hex()], 'lookup key mismatch')
        (numbers,) = re.findall(r'^\s*value: \[([0-9 ]*)\]$', output, re.M)
        return bytes(map(int, numbers.split()))


def postings(snapshot, collection, expected):
    schema = json.loads(snapshot.value(b's/collection/id/' + collection))
    require(schema['IsActive'] is True and schema['Name'] == 'Entries'
            and schema['CollectionID'].encode() == collection and schema['Indexes'] == [INDEX]
            and schema['EncryptedIndexes'] == [], 'unexpected stored catalog')
    require(snapshot.value(b's/collection/shortID/' + collection) == b'1', 'wrong collection short ID')
    require(snapshot.value(b's/seq/indexepoch/1/1') == (1).to_bytes(8, 'big'), 'wrong allocated epoch')
    rows = []
    for key in sorted(k for k in snapshot.keys if k.startswith(PREFIX)):
        match = ENTRY.fullmatch(key[len(PREFIX):])
        require(match is not None and snapshot.value(key) == b'', 'unknown posting format or epoch')
        label, short = match.groups()
        forward = b's/d/s/' + short
        doc = snapshot.value(forward)
        require(re.fullmatch(rb'bae-[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}', doc), 'invalid DocID')
        reverse = b's/d/p/' + doc
        doc_ref = snapshot.value(reverse)
        require(doc_ref == b'\x89' + short, 'reverse DocRef mismatch')
        alias = b's/d/r/' + short + b'/' + doc
        require(snapshot.value(alias) == doc, 'alias key/value mismatch')
        rows.append(dict(label=label.decode(), doc_id=doc.decode(), posting_key_hex=key.hex(),
                         short_to_doc_key_hex=forward.hex(), doc_ref_hex=doc_ref.hex(),
                         alias_value=doc.decode()))
    actual = sorted((row['label'], row['doc_id']) for row in rows)
    require(actual == sorted(expected), 'active posting set differs from logical document roles')
    return rows


def observe(reader, root):
    with reader.open('rb') as f:
        require(file_digest(f, 'sha256').hexdigest() == READER, 'wrong Badger executable')
    report = json.loads((root / 'report.json').read_text())
    require(report['binary_sha256'] == ENGINE and report['declared_source_revision'] == REVISION
            and report['engine'] == 'go', 'wrong replay engine')
    fetches = [p['index_fetches'] for p in report['plans']]
    require(report['logical_history'] == report['indexed_work'] == 'passed' and fetches == [0,1,1,1,1],
            'logical history or indexed work not observed')
    exits = [p['exit'] for p in report['processes']]
    require(exits == [0,0,0] and all(not p['forced'] for p in report['processes']), 'unclean shutdown')
    (listing,) = [c for c in report['commands'] if c['name'] == 'list-indexes']
    (catalog,) = json.loads(listing['stdout'])
    require(listing['exit'] == 0 and catalog['CollectionName'] == 'Entries' and catalog['Description'] == INDEX
            and catalog['Execution']['Subject'] == '1' and catalog['Execution']['Status'] == 3,
            'unexpected index listing')
    collection = catalog['Execution']['CollectionID'].encode()
    docs = report['documents']
    original, inserted = (docs[role]['_docID'] for role in ('original', 'inserted'))
    require(original != inserted, 'expected different document IDs')
    stages = [('first-stop', {'before':original}), ('second-stop', {'after':original,'other':inserted})]
    snapshots = {stage: postings(Snapshot(reader, root / stage), collection, expected.items()) for stage, expected in stages}
    return dict(engine_revision=REVISION, engine_sha256=ENGINE, reader_sha256=READER,
                expected_corpus_revision='878c07f2efde6d79c19943f4041d1a754576fda6',
                logical_history=report['logical_history'], indexed_work=report['indexed_work'],
                runner_index_identity=report['index_identity'], runner_active_postings=report['active_postings'],
                index_fetches=fetches, server_exits=exits, collection_id=collection.decode(),
                sole_index=INDEX, physical_scope='latest visible keys under 642f892f892f; only epoch 1 observed',
                active_postings=snapshots)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('badger', type=Path)
    parser.add_argument('run_directory', type=Path)
    args = parser.parse_args()
    print(json.dumps(observe(args.badger.resolve(), args.run_directory), indent=2))
