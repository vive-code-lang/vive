"""Replay the independent vector oracles through typed SDK clients."""
from functools import cache
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.fixtures.core import BIN, collection_rows, provider_interface

STDLIB = Path(__file__).resolve().parents[1] / 'stdlib'
CLIENT = STDLIB / 'vector/typed.vive'
SEARCH = STDLIB.parent / 'resources/resident-word-loans/history.vive'
IMPORTS = 'import std.vector as v\nimport std.owned_vector (vector_read_word, vector_replace_word)\n'


@cache
def roles():
    lib = STDLIB.parents[2] / 'core/std/owned_vector.vive'
    return {entry['name']: entry['formals'] for entry in provider_interface(lib)['procedures']}


def mask(slot):
    return slot['entry'], slot['ok'], slot['err']


class VectorCases(unittest.TestCase):
    def replay(self, packet, entry, source=CLIENT):
        data = json.loads((STDLIB / packet / 'CASES.json').read_text())
        cases = data['cases'] + data.get('guard_controls', []) if isinstance(data, dict) else data
        for case, row in zip(cases, collection_rows(source, cases, entry=entry), strict=True):
            with self.subTest(case=case['id']):
                if 'reference_expected' in case:
                    self.assertEqual(row, case['reference_expected'])
                else:
                    self.assertEqual((row['status'], row['words'], row['elements_held']),
                                     ('returned', case['words'], 0))

    def refuses(self, source, reason):
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / 'caller.vive'
            path.write_text(IMPORTS + source + '\n')
            check = subprocess.run([BIN / 'vive', 'check', path], capture_output=True, text=True)
            self.assertNotEqual(check.returncode, 0)
            self.assertIn(reason, check.stderr)
