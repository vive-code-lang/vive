"""Snapshot and project private record cases through checked calls."""
from pathlib import Path
import unittest

from surface.tests.records.checked import replay
from surface.tools.native_frontend import Diagnostic, request

SOURCE = Path(__file__).resolve().parents[1] / 'records/outcomes/values.vive'


class RecordOutcomes(unittest.TestCase):
    def test_explicit_inferred_and_named_results(self):
        replay(self, SOURCE, {
            'CASES.json': {
                'P01-result-explicit': 'explicit',
                'P02-result-inferred-input': 'inferred',
                'P03-named-record-payload': 'named',
            },
            'informed/CASES.json': {
                'A01-three-scalar-word-record-payload': 'nested',
                'A02-result-status-sensitive': 'status',
                'A03-named-status-sensitive': 'named_status',
                'A04-typed-local-input': 'typed',
            },
        })

    def test_private_payload_cannot_be_reconstructed_by_an_importer(self):
        source = '''import "values.vive" as local
pub fn read():word
  item := local.Pair(0, true)
  return word(item.left)
'''
        with self.assertRaisesRegex(Diagnostic, 'Pair'):
            request('check', path=SOURCE.with_name('client.vive'), source=source)
