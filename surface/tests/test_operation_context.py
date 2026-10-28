"""Independent scope and losslessness controls for offline operation cards."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.authoring.operations.context_cards import select, tabulate, untabulate

ROOT = Path(__file__).resolve().parents[2]


class OperationContext(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cases = json.loads((ROOT/'surface/authoring/operations/context-cases.json').read_text())
        cls.record = json.loads((ROOT/'docs/spec/results/surface-operation-continuation-probe.json').read_text())
        cls.query = json.loads(next(c['stdout'] for c in cls.record['commands']
                                   if c['label'] == 'baseline-body-query'))

    def test_frozen_scopes_keep_complete_exits_and_exact_anchors(self):
        for case in self.cases['cases']:
            with self.subTest(case=case['id']):
                result = select(self.query, case['operations'])
                self.assertEqual([p['name'] for p in result['procedures']], case['operations'])
                self.assertEqual([n['name'] for n in result['nominals']], case['nominals'])
                self.assertEqual(result, untabulate(tabulate(result)))
                for procedure in result['procedures']:
                    self.assertNotIn(procedure['name'], self.cases['excluded_authority'])
                    for formal in procedure['formals']:
                        if formal['ty']['kind'] == 'nominal':
                            self.assertEqual(formal['loanFrom'], 'slot')
                    for edge, names in case['roles'].get(procedure['name'], {}).items():
                        self.assertEqual([f['name'] for f in procedure['formals'] if f[edge]], names)

    def test_extra_facts_survive_without_equating_missing_and_null(self):
        query = deepcopy(self.query)
        query['future_envelope_fact'] = {'checked': True}
        target = next(p for p in query['procedures'] if p['name'] == 'target_first')
        target['future_fact'] = 'preserve me'
        target['formals'][0]['future_formal_fact'] = None
        result = select(query, ['target_first'])
        self.assertEqual(result['future_envelope_fact'], {'checked': True})
        self.assertEqual(result['procedures'][0]['future_fact'], 'preserve me')
        packed = tabulate(result)
        self.assertIsInstance(packed['procedures'][0]['formals'], list)
        self.assertIn('future_formal_fact', packed['procedures'][0]['formals'][0])
        self.assertNotIn('future_formal_fact', packed['procedures'][0]['formals'][1])
        self.assertEqual(result, untabulate(packed))
        self.assertEqual(query['procedures'][0], self.query['procedures'][0])

    def test_nominal_dependencies_are_transitive_and_closed(self):
        query = deepcopy(self.query)
        both = next(n for n in query['nominals'] if n['name'] == 'Both')
        # Extra declaration metadata must not lose a newly referenced type.
        both['future_metadata'] = {'kind': 'nominal', 'name': 'Submitted', 'arguments': []}
        result = select(query, ['target_first'])
        self.assertIn('Submitted', [n['name'] for n in result['nominals']])
        both['future_metadata']['name'] = 'Missing'
        with self.assertRaisesRegex(ValueError, 'missing nominal declaration: Missing'):
            select(query, ['target_first'])

    def test_private_unknown_and_duplicate_selections_reject(self):
        for names in ([], ['target_first', 'target_first'], ['unknown'], ['decode_target']):
            with self.subTest(names=names), self.assertRaises(ValueError):
                select(self.query, names)

    def test_same_cards_do_not_hide_observed_semantic_drift(self):
        for mutant in self.cases['same_contract_different_behavior']:
            query = json.loads(next(c['stdout'] for c in self.record['commands']
                                    if c['label'] == mutant+'-body-query'))
            self.assertEqual(query, self.query)
            for case in self.cases['cases']:
                self.assertEqual(tabulate(select(query, case['operations'])),
                                 tabulate(select(self.query, case['operations'])))
            self.assertNotEqual(self.record['observations'][mutant+'-reference'],
                                self.record['observations']['baseline-reference'])
            self.assertNotEqual(self.record['observations'][mutant+'-clang_O2'],
                                self.record['observations']['baseline-clang_O2'])

    def test_tables_do_not_silently_truncate_or_duplicate_fields(self):
        result = tabulate(select(self.query, ['target_first']))
        for mutation in ('short-row', 'repeated-key'):
            changed = deepcopy(result); table = changed['procedures'][0]['formals']
            if mutation == 'short-row': table['rows'][0].pop()
            else: table['keys'][0] = table['keys'][1]
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                untabulate(changed)


if __name__ == '__main__':
    unittest.main()
