"""Check the eight saved Rust transaction histories for each installer profile."""
import argparse
import hashlib
import json
from pathlib import Path
import re

PROFILES = {'stock': None, 'default': 'port.py', 'native': 'port.py --native-core core --surface surface'}
COMMITS = {'discard': [['ack', 'discard']], 'disjoint': [['ack', 'ack']],
           'conflict': [['ack', '409'], ['409', 'ack']]}
CRASH = {'pending': ('unsent', ['old']), 'acknowledged': ('ack', ['new']),
         'wal-before': ('disconnected', ['old']), 'wal-after': ('disconnected', ['old', 'new']),
         'enospc': ('507', ['old'])}


def require(ok, field):
    if not ok:
        raise ValueError(field)


def same(actual, expected, field):
    # Python equality alone accepts False as exit 0 and True as sequence 1.
    require(json.dumps(actual, sort_keys=True, allow_nan=False) == json.dumps(expected, sort_keys=True), field)


def document(doc_id, seq, label):
    require(type(doc_id) is str and doc_id, 'missing document ID')
    return dict(_docID=doc_id, seq=seq, label=label, handle=label)


def postings(rows):
    return sorted([r['label'], r['_docID']] for r in rows)


def check_reader(reader, rows, ids, name):
    same(reader['rows'], rows, name + ' rows')
    same(reader['ids_checked'], sorted(ids), name + ' ID coverage')
    same(reader['refused_handles'], [r['handle'] for r in rows], name + ' uniqueness')
    same(reader['index_fetches'], {field: {r[field]: 1 for r in rows} for field in ('label', 'handle')},
         name + ' indexed reads')


def check_case(case, row):
    require(row['status'] == 'passed', 'producer status')
    killed = case in CRASH and case != 'enospc'
    same(row['exit'], dict(writer=-9 if killed else 0, stock=0, second=0), 'process exits')
    a, b = (r['_docID'] for r in row['initial'])
    old = [document(a, 1, 'first'), document(b, 2, 'second')]
    same(row['initial'], old, 'initial rows')
    require(a != b, 'duplicate initial ID')
    ids = {a, b}
    state = row['state']
    if case in COMMITS:
        replies = row['commits']
        require(replies in COMMITS[case] and state == case and 'commit' not in row, 'commit replies')
        winner = 'alpha' if replies[0] == 'ack' else 'beta'
        expected = [document(a, 1, winner), document(b, 2, 'beta') if case == 'disjoint' else old[1]]
    else:
        reply, outcomes = CRASH[case]
        require(row['commit'] == reply and state in outcomes and 'commits' not in row, 'illegal recovery')
        c = row['pending_rows'][2]['_docID']
        pending = [document(a, 1, 'alpha'), document(b, 2, 'beta'), document(c, 3, 'gamma')]
        same(row['pending_rows'], pending, 'pending rows')
        require(c not in ids, 'duplicate inserted ID')
        ids.add(c)
        if case == 'acknowledged':
            d = row['uncommitted']['_docID']
            same(row['uncommitted'], document(d, 4, 'pending'), 'uncommitted row')
            require(d not in ids, 'duplicate uncommitted ID')
            ids.add(d)
        expected = old if state == 'old' else pending
    if case in ('wal-before', 'wal-after', 'enospc'):
        size = row['wal']['requested']
        require(type(size) is int and size > 21, 'invalid WAL group')
        same(row['wal'], dict(method='pwrite64', requested=size, forwarded=size if case == 'wal-after' else 0),
             'WAL forwarding')
    else:
        require('wal' not in row, 'unexpected WAL event')
    same(row['reopened'], expected, 'recovered rows')
    same(row['closed_postings'], postings(expected), 'closed postings')
    check_reader(row['stock'], expected, ids, 'stock')
    fresh_id = row['fresh']['_docID']
    require(fresh_id not in ids, 'reused document ID')
    fresh = document(fresh_id, 100, 'alpha' if state == 'old' else 'first')
    same(row['fresh'], fresh, 'fresh write')
    final = [*expected, fresh]
    check_reader(row['second'], final, ids | {fresh_id}, 'second')
    for key in ('fresh_postings', 'final_postings'):
        same(row[key], postings(final), key)


def unique(pairs):
    result = dict(pairs)
    require(len(result) == len(pairs), 'duplicate JSON key')
    return result


def add_identity_options(parser):
    parser.add_argument('--sources-sha256', help='independently retained SHA-256 of sources.json')
    parser.add_argument('--binaries', nargs=3, type=Path, metavar=('STOCK', 'DEFAULT', 'NATIVE'),
                        help='compare the three retained CLI files; requires --sources-sha256')


def check_identity(binaries, digest, expected, files):
    if expected is not None:
        require(expected == digest, 'sources.json differs from independent digest')
    if files is None:
        return None
    require(expected is not None, 'binary checks require --sources-sha256')
    verified = {}
    for arm, path in zip(PROFILES, files, strict=True):
        with path.open('rb') as stream:
            value = hashlib.file_digest(stream, 'sha256').hexdigest()
        require(value == binaries[arm]['binary_sha256'], 'binary digest mismatch: ' + arm)
        verified[arm] = value
    return verified


def audit(directory, *, sources_sha256=None, binaries=None):
    digests = {}

    def read(name):
        raw = (directory / name).read_bytes()
        digests[name] = hashlib.sha256(raw).hexdigest()
        return json.loads(raw, object_pairs_hook=unique)

    sources = read('sources.json')
    require(sources['rust_revision'] == '76e33a06a85d4e5108a59f2aac92070df70e51de' and
            sources['port_revision'] == '878c07f2efde6d79c19943f4041d1a754576fda6', 'unexpected application pins')
    builds = sources['binaries']
    require(builds.keys() == PROFILES.keys(), 'installer inventory')
    require(len({b['build'] for b in builds.values()}) == 1, 'different build commands')
    hashes = {b['binary_sha256'] for b in builds.values()}
    require(len(hashes) == 3 and all(re.fullmatch('[0-9a-f]{64}', h) for h in hashes), 'binary identities')
    verified = check_identity(builds, digests['sources.json'], sources_sha256, binaries)
    outcomes = {}
    for arm, installer in PROFILES.items():
        require(builds[arm]['installer'] == installer, 'installer: ' + arm)
        histories = read(f'consumer/transactions-{arm}.json')
        require(histories.keys() == COMMITS.keys() | CRASH.keys(), 'history inventory: ' + arm)
        for case, row in histories.items():
            try:
                check_case(case, row)
            except (ValueError, KeyError, TypeError, IndexError) as exc:
                raise ValueError(f'{arm}/{case}: {exc}') from exc
        outcomes[arm] = dict(conflict=histories['conflict']['commits'], wal_after=histories['wal-after']['state'])
    return dict(scope='saved-transactions', histories=len(outcomes) * (len(COMMITS) + len(CRASH)),
                compiler=sources['pilot_compiler'], outcomes=outcomes, receipt_sha256=digests,
                sources_digest_checked=sources_sha256 is not None, verified_binary_sha256=verified)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('receipts', type=Path)
    add_identity_options(parser)
    args = parser.parse_args()
    try:
        print(json.dumps(audit(args.receipts, sources_sha256=args.sources_sha256,
                               binaries=args.binaries), sort_keys=True))
    except (OSError, ValueError, TypeError, KeyError, IndexError, AttributeError) as error:
        parser.exit(1, f'rejected: {error}\n')
