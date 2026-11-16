"""Known host schemas remain closed without inventing language authority."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import unittest

from surface.tools.core_declarations import select_declarations

ROOT = Path(__file__).resolve().parents[3]


class HostDeclarationSelection(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.contract = json.loads((ROOT/'surface/tests/interfaces/host-selection.json').read_text())

    def test_frozen_selected_names_order_and_exact_metadata(self):
        for case in self.contract['positive']:
            query = deepcopy(self.contract['query'])
            snapshot = deepcopy(query)
            selected = select_declarations(query, case['select'])
            with self.subTest(case=case['id']):
                self.assertEqual([p['name'] for p in selected['procedures']], case['procedures'])
                self.assertEqual([n['name'] for n in selected['nominals']], case['nominals'])
                self.assertEqual(selected['nominals'], [n for n in query['nominals'] if n['name'] in case['nominals']])
                self.assertEqual(query, snapshot)
                selected['procedures'][0]['formals'].clear()
                if selected['nominals']:
                    selected['nominals'][0]['constructible'] = 'changed in selected copy'
                self.assertEqual(query, snapshot)

    def test_missing_or_malformed_visible_host_dependencies_fail_closed(self):
        for mutation in self.contract['negative']:
            query = deepcopy(self.contract['query'])
            names = ['ordering_host']
            if mutation == 'missing-direct-host-schema':
                query['nominals'] = [n for n in query['nominals'] if n['name']!='Order']
            elif mutation == 'missing-nested-host-schema':
                query['nominals'] = [n for n in query['nominals'] if n['name']!='Condition']
            elif mutation == 'malformed-host-name':
                query['procedures'][1]['formals'][0]['ty']['name'] = False
            elif mutation == 'duplicate-schema':
                query['nominals'].append(deepcopy(query['nominals'][0]))
            else:
                names = ['private_and_invisible']
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                select_declarations(query, names)

    def test_host_and_nominal_dependency_cycles_terminate(self):
        query = deepcopy(self.contract['query'])
        order = next(n for n in query['nominals'] if n['name']=='Order')
        private = next(n for n in query['nominals'] if n['name']=='Private')
        order['future'] = {'kind':'host-slice','element':{'kind':'host-record','name':'Private'}}
        private['future'] = {'kind':'nominal','name':'Order'}
        selected = select_declarations(query, ['opaque'])
        self.assertEqual([n['name'] for n in selected['nominals']], ['Order','Condition','Private'])
        self.assertEqual(next(n for n in selected['nominals'] if n['name']=='Private')['fields'], [])

    def test_envelope_facts_preserve_host_dependencies_without_guessing_names(self):
        query = deepcopy(self.contract['query'])
        query['future'] = {'kind':'unknown-kind','name':'Secret','ordered':[3,1,None],
                           'inner':{'kind':'host-slice','element':{'kind':'host-record','name':'Index'}}}
        selected = select_declarations(query, ['scalar'])
        self.assertEqual([n['name'] for n in selected['nominals']], ['IndexField','Index'])
        self.assertEqual(selected['future'], query['future'])

    def test_retained_actual_Core_projection_keeps_all_four_host_schemas(self):
        baseline = json.loads(gzip.decompress((ROOT/'docs/research/results/host-schema-selection/baseline.json.gz').read_bytes()))
        self.assertEqual(baseline['status'], 'passed-baseline-defect-reproduction')
        self.assertEqual(baseline['actual_selected_nominals'], [])
        selected = select_declarations(baseline['full'], ['ordering_host'])
        self.assertEqual([n['name'] for n in selected['nominals']],
                         self.contract['actual_ordering_expected']['nominals'])
        self.assertEqual(selected, baseline['full'])


if __name__ == '__main__':
    unittest.main()
