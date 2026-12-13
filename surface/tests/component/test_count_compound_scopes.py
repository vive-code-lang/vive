"""Compound expressions preserve ownership and public return contracts."""
import json
from pathlib import Path
import unittest

from surface.tests.fixtures.compound_scopes import replay


PACKET = Path(__file__).resolve().parents[1] / 'resources/count-compound-scopes'


class CountCompoundScopes(unittest.TestCase):
    def test_both_selected_payloads_preserve_cleanup_and_refusals(self):
        worker = (PACKET / 'current.vive').read_text().replace('../compound-failure-scopes/', '')
        replay(self, PACKET, imported=False, worker=worker, domains=('Count', 'Mode'),
               parameters=(('step', 'Step'), ('mode', 'Mode')))

    def test_header_control_correction_preserves_all_other_frozen_recipes(self):
        original = json.loads((PACKET / 'ROUTE-CASES.json').read_text())
        adopted = json.loads((PACKET / 'ROUTE-ADOPTION.json').read_text())
        old = {row['id']: row for row in original['rows']}
        new = {row['id']: row for row in adopted['rows']}
        self.assertEqual(set(old), set(new))
        changed = {key for key in old if old[key] != new[key]}
        self.assertEqual(changed, {'count-header', 'nested-count-header'})
        for key in changed:
            self.assertEqual(old[key]['expected_code'], new[key]['expected_code'])
            self.assertEqual(old[key]['expected_message'], new[key]['expected_message'])
        self.assertEqual((PACKET / 'RawRoute.lean').read_text().replace(
            '"ROUTE-CASES.json"', '"ROUTE-ADOPTION.json"'),
            (PACKET / 'RawRouteAdopted.lean').read_text())


if __name__ == '__main__':
    unittest.main()
