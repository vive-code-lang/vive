#!/usr/bin/env python3
"""Read the Entries/by_label postings from a closed Go Badger fixture copy."""

import argparse
import base64
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from indexed_reopen_stock import INDEX, require, server


SCHEMA_PREFIX = 'system/collection/id/'
SHORT_ID_PREFIX = 'system/collection/shortID/'
INDEX_PREFIX = 'data/\ufffd/\ufffd/'
DOC_ID = r'bae-[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}'
INDEX_KEY = re.compile(INDEX_PREFIX + rf'\x06([a-z]+)\x00\x01/\x06({DOC_ID})\x00\x01')


def active_postings(log):
    entries = {}
    for line in log.splitlines():
        row = json.loads(line)
        if (row.get('$name'), row.get('$msg')) != ('db', ''):
            continue
        (key, value), = [(key, value) for key, value in row.items() if not key.startswith('$')]
        require(key not in entries, 'duplicate key in Go dump')
        entries[key] = value

    # Go renders both one-byte encoded IDs as U+FFFD in JSON. Verify the
    # single-collection, single-index shape before interpreting this prefix.
    (schema_key, schema_value), = [(key, value) for key, value in entries.items() if key.startswith(SCHEMA_PREFIX)]
    collection = json.loads(base64.b64decode(schema_value, validate=True))
    collection_id = schema_key.removeprefix(SCHEMA_PREFIX)
    index = {'Name': INDEX, 'ID': 1, 'Fields': [{'Name': 'label', 'Descending': False}], 'Unique': False}
    require(collection['Name'] == 'Entries' and collection['CollectionID'] == collection_id
            and collection['IsActive'] is True and collection['Indexes'] == [index]
            and collection['EncryptedIndexes'] == [], 'unexpected Go collection or index metadata')
    require(base64.b64decode(entries[SHORT_ID_PREFIX + collection_id], validate=True) == b'1',
            'unexpected Go collection short ID')

    active = []
    for key, value in entries.items():
        if key.startswith(INDEX_PREFIX):
            match = INDEX_KEY.fullmatch(key)
            require(match is not None and value == '', 'unexpected Go posting encoding')
            label, doc_id = match.groups()
            active.append(dict(label=label, id=doc_id))
    return active


def observe(binary, store):
    receipt = dict(index=INDEX, method='go-badger-snapshot-dump', active=[], processes=[])
    with tempfile.TemporaryDirectory(prefix='go-postings-', dir=store.parent) as temp:
        work = Path(temp)
        snapshot = work / 'snapshot'
        log = work / 'dump.log'
        try:
            shutil.copytree(store / 'data', snapshot / 'data')
            options = ('--log-level', 'info', '--log-format', 'json')
            with server(binary, 'go', snapshot, work, receipt['processes'], 'dump', log_options=options) as (_, address):
                argv = [str(binary), 'client', 'dump', '--rootdir', str(snapshot), '--url', address,
                        '--no-keyring', '--log-level', 'error']
                receipt['dump'] = dict(argv=argv, exit=None)
                result = subprocess.run(argv, cwd=work, text=True, capture_output=True, timeout=20)
                receipt['dump'].update(exit=result.returncode, stdout=result.stdout, stderr=result.stderr)
                require(result.returncode == 0, f'Go client dump exited {result.returncode}')
            receipt['active'] = active_postings(log.read_text())
        except (ValueError, KeyError, OSError, subprocess.TimeoutExpired) as error:
            receipt['failure'] = str(error)
        finally:
            if log.exists():
                receipt['log'] = log.read_text(errors='replace')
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
