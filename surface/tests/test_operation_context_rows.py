"""Exact context round trips retain facts that custody alone cannot distinguish."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.authoring.operations.context_cards import select
from surface.authoring.operations.context_rows import pack, unpack

ROOT = Path(__file__).resolve().parents[2]
serialize = lambda value: json.dumps(value, separators=(',', ':'), ensure_ascii=False, allow_nan=False)


class ContextRows(unittest.TestCase):
    def round_trip(self, value):
        # Equality alone would miss object-key reordering and bool/integer swaps.
        self.assertEqual(serialize(value), serialize(unpack(pack(value))))

    def test_frozen_values_and_malformed_encoded_neighbors(self):
        cases = json.loads((ROOT / 'surface/authoring/operations/context-row-cases.json').read_text())
        for case in cases['round_trips']:
            with self.subTest(case=case['id']): self.round_trip(case['value'])
        for case in cases['reject']:
            with self.subTest(case=case['id']), self.assertRaises(ValueError): unpack(case['value'])

    def test_actual_provider_edits_retain_order_bindings_and_new_ambient_input(self):
        record = json.loads((ROOT / 'docs/research/results/operation-lexical-provider-edits.json').read_text())
        queries = {c['label']: json.loads(c['stdout']) for c in record['commands'] if c['label'].endswith('-query')}
        self.assertEqual(len(queries), 18)
        for query in queries.values(): self.round_trip(query)
        for contract in record['contracts'].values(): self.round_trip(contract)
        base = pack(queries['baseline-compiled-query'])
        for name in ('reorder-fresh', 'rename-repaired', 'ambient-input', 'retained-handled'):
            self.assertNotEqual(base, pack(queries[name + '-compiled-query']))
        self.assertEqual(base, pack(queries['swap-source-outputs-compiled-query']))
        self.assertNotEqual(pack(record['contracts']['baseline']), pack(record['contracts']['swap-source-outputs']))

    def test_body_policy_changes_do_not_invent_interface_evidence(self):
        record = json.loads((ROOT / 'docs/research/results/operation-lexical-source-selector.json').read_text())
        queries = [json.loads(c['stdout']) for c in record['commands'] if c['label'].endswith('-query')]
        self.assertEqual(len(queries), 7)
        encoded = [pack(query) for query in queries]
        self.assertTrue(all(item == encoded[0] for item in encoded))
        # The original receipts separately observe all four refusals and both
        # wrong policies. An exact encoding of identical types cannot expose them.

    def test_arbitrary_metadata_and_marker_names_survive_selected_queries(self):
        record = json.loads((ROOT / 'docs/research/results/operation-lexical-provider-edits.json').read_text())
        query = json.loads(next(c['stdout'] for c in record['commands'] if c['label'] == 'baseline-compiled-query'))
        query['procedures'][0]['future'] = {'@': 0, 'rows': [[False, None]], 'κλειδί': '🍋'}
        for proc in query['procedures']:
            for formal in proc['formals']: formal['unknown_fact'] = [False, None, 0]
        self.round_trip(query)
        selected = select(query, ['target_first', 'late_ack', 'on_ready']); self.round_trip(selected)
        altered = deepcopy(selected); altered['procedures'][0]['formals'].reverse()
        self.assertNotEqual(pack(selected), pack(altered))


if __name__ == '__main__':
    unittest.main()
