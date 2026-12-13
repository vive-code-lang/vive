"""Append retains both owners on success and on denied growth."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.fixtures.core import BIN, collection_rows

COLLECTIONS = Path(__file__).resolve().parents[1] / 'collections'
PAIR = COLLECTIONS / 'typed/pair.vive'
CASES = json.loads((COLLECTIONS / 'retained-pair/CASES.json').read_text())['cases']


class RetainedCollectionPair(unittest.TestCase):
    def test_both_formal_orders_preserve_sequences_and_reusable_donor(self):
        with tempfile.TemporaryDirectory() as temporary:
            reverse = Path(temporary) / 'reversed.vive'
            source = PAIR.read_text().replace('edit vec donor:', 'edit donor vec:')
            reverse.write_text(source.replace('invoke join vec donor', 'invoke join donor vec'))
            for path in (PAIR, reverse):
                rows = collection_rows(path, CASES, entry='run')
                for case, row in zip(CASES, rows, strict=True):
                    with self.subTest(order=path.stem, case=case['id']):
                        self.assertEqual(row, case['reference_expected'])

    def test_grants_are_distinct_and_writable(self):
        source = PAIR.read_text()
        join = 'fn join(edit vec donor:Numbers)'
        probes = (
            ('invoke join vec donor', 'invoke join vec vec', 'duplicate slot'),
            (join, 'fn join(edit vec:Numbers, donor:Numbers)', "declares 'edit donor:"),
            (join, 'opaque record Other storage:buffer<word>\nfn join(edit vec:Numbers, edit donor:Other)',
             'expected Other, found Numbers'),
            ('edit donor.storage)', 'donor.storage)', "declares 'edit donor:"),
            ('edit donor.storage)', 'edit donor)', 'expected buffer<word>, found Numbers'),
            ('edit donor.storage)', 'edit donor.storage, 0)', 'append expects 2 inputs'),
        )
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'pair.vive'
            for old, new, reason in probes:
                with self.subTest(operation=new):
                    path.write_text(source.replace(old, new, 1))
                    checked = subprocess.run([BIN / 'vive', 'check', path], capture_output=True, text=True)
                    self.assertNotEqual(checked.returncode, 0)
                    self.assertIn(reason, checked.stderr)
