"""Append retains both owners on success and on denied growth."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.fixtures.core import BIN, collection_rows

COLLECTIONS = Path(__file__).resolve().parents[1] / 'collections'
PAIR = COLLECTIONS / 'typed/pair.vive'
CLIENT = PAIR.read_text()
BATCH = PAIR.with_name('batch.vive').read_text()
CASES = json.loads((COLLECTIONS / 'retained-pair/CASES.json').read_text())['cases']


def fixture(directory, batch, client=CLIENT):
    path = Path(directory) / 'pair.vive'
    path.write_text(client)
    path.with_name('batch.vive').write_text(batch)
    return path


def replay(test, path):
    rows = collection_rows(path, CASES, entry='run')
    for case, row in zip(CASES, rows, strict=True):
        with test.subTest(case=case['id']):
            test.assertEqual(row, case['reference_expected'])


def refused(test, path, reason):
    check = subprocess.run([BIN / 'vive', 'check', path], capture_output=True, text=True)
    test.assertNotEqual(check.returncode, 0)
    test.assertIn(reason, check.stderr)


class RetainedCollectionPair(unittest.TestCase):
    def test_both_formal_orders_preserve_sequences_and_reusable_donor(self):
        replay(self, PAIR)
        with tempfile.TemporaryDirectory() as temporary:
            reverse = fixture(temporary, BATCH.replace('edit vec donor:', 'edit donor vec:'),
                              CLIENT.replace('invoke join vec donor', 'invoke join donor vec'))
            replay(self, reverse)

    def test_grants_are_distinct_and_writable(self):
        join = 'pub fn join(edit vec donor:Numbers)'
        probes = (
            (join, 'pub fn join(edit vec:Numbers, donor:Numbers)', "declares 'edit donor:"),
            (join, 'pub opaque record Other storage:buffer<word>\npub fn join(edit vec:Numbers, edit donor:Other)',
             'expected batch.Other, found Numbers'),
            ('edit donor.storage)', 'donor.storage)', "declares 'edit donor:"),
            ('edit donor.storage)', 'edit donor)', 'expected buffer<word>, found Numbers'),
            ('edit donor.storage)', 'edit donor.storage, 0)', 'append expects 2 inputs'),
        )
        with tempfile.TemporaryDirectory() as temporary:
            alias = CLIENT.replace('invoke join vec donor', 'invoke join vec vec')
            refused(self, fixture(temporary, BATCH, alias), 'duplicate slot')
            for old, new, reason in probes:
                with self.subTest(operation=new):
                    refused(self, fixture(temporary, BATCH.replace(old, new, 1)), reason)
