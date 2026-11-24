#!/usr/bin/env python3
"""Read the Entries/by_label postings from a closed Rust Regolith fixture copy."""

import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from indexed_reopen_stock import INDEX, require


COLLECTION = '[Systemstore] s/collection/id/'
COLLECTION_NAME = '[Systemstore] s/collection/name/'
INDEX_SEQUENCE = '[Datastore] d/seq/index/'
INDEX_PREFIX = '[Datastore] d/\x01/\x01/'
REVERSE_PREFIX = '[Systemstore] s/d/r/'
DOC_ID = r'bae-[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}'
REVERSE_KEY = re.compile(re.escape(REVERSE_PREFIX) + rf'(.+)/({DOC_ID}) \([0-9]+ bytes\)')
POSTING = re.compile(re.escape(INDEX_PREFIX) + r'\x06([a-z]+)\x00\x01/(.+) \(0 bytes\)')


def active_postings(dump):
    lines = dump.split('\n')
    collections = [line for line in lines if line.startswith(COLLECTION)]
    names = [line for line in lines if line.startswith(COLLECTION_NAME)]
    sequences = [line for line in lines if line.startswith(INDEX_SEQUENCE)]
    require(len(collections) == 1 and len(names) == 1 and names[0].startswith(COLLECTION_NAME + 'Entries (')
            and sequences == [INDEX_SEQUENCE + '1 (4 bytes)'], 'unexpected Rust collection or index namespace')

    document_ids = {}
    for line in lines:
        if line.startswith(REVERSE_PREFIX):
            match = REVERSE_KEY.fullmatch(line)
            require(match is not None, 'unexpected Rust reverse document key')
            internal_id, doc_id = match.groups()
            require(internal_id not in document_ids, 'ambiguous rendered Rust document key')
            document_ids[internal_id] = doc_id

    active = []
    for line in lines:
        if line.startswith(INDEX_PREFIX):
            match = POSTING.fullmatch(line)
            require(match is not None, 'unexpected Rust posting encoding')
            label, internal_id = match.groups()
            require(internal_id in document_ids, 'Rust posting has no reverse document key')
            active.append(dict(label=label, id=document_ids[internal_id]))
    return active


def observe(binary, store):
    receipt = dict(index=INDEX, method='rust-regolith-snapshot-dump', active=[])
    with tempfile.TemporaryDirectory(prefix='rust-postings-', dir=store.parent) as temp:
        work = Path(temp)
        snapshot = work / 'snapshot'
        try:
            shutil.copytree(store / 'data', snapshot / 'data')
            argv = [str(binary), 'server-dump', '--rootdir', str(snapshot), '--no-keyring', '--log-level', 'error']
            receipt['dump'] = dict(argv=argv, exit=None)
            result = subprocess.run(argv, cwd=work, capture_output=True, timeout=30)
            receipt['dump'].update(exit=result.returncode, stdout=result.stdout.decode(errors='replace'),
                                   stderr=result.stderr.decode(errors='replace'))
            require(result.returncode == 0, f'Rust server dump exited {result.returncode}')
            receipt['active'] = active_postings(result.stdout.decode())
        except (ValueError, OSError, subprocess.TimeoutExpired) as error:
            receipt['failure'] = str(error)
    return receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('binary', type=Path)
    parser.add_argument('store', type=Path)
    args = parser.parse_args()
    receipt = observe(args.binary.resolve(), args.store.resolve())
    print(json.dumps(receipt))
    return int('failure' in receipt)


if __name__ == '__main__':
    raise SystemExit(main())
