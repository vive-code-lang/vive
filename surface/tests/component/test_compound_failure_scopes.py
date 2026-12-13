"""Compound and outlined choices settle both files on every exit."""
import json
import unittest

from surface.tests.fixtures.compound_scopes import ROOT, SOURCE as PACKET, replay


class CompoundFailureScopes(unittest.TestCase):
    def test_both_caller_shapes_preserve_results_and_reverse_cleanup(self):
        replay(self, PACKET, imported=False)

    def test_only_exact_historical_keep_rows_are_adopted(self):
        adoptions = json.loads((PACKET / 'ADOPTION.json').read_text())['rows']
        self.assertEqual({r['original_row'] for r in adoptions},
                         {'resource-graph-compound-join', 'resource-graph-outcome-result'})
        for item in adoptions:
            original = json.loads((ROOT / item['source_file']).read_text())
            row = next(r for r in original['rows'] if r['id'] == item['original_row'])
            self.assertEqual(row, item['exact_original_row'])
            self.assertEqual(row['expected_code'], item['original_status_preserved'])
