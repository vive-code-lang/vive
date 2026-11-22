"""Counted ordinary owner admission; physical behavior has independent fixtures."""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, export, load
from surface.tests.component.test_owner_stack import library
from surface.tests.component import test_count_instances as instances
from surface.tests.component import test_count_resource_source as resources

HERE = Path(__file__).parents[1] / 'resources/count-four'


class CountOwnerStack(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        instances.CountInstances.setUpClass()
        resources.CountResourceSource.setUpClass()

    def test_four_owner_count_body_emits_both_call_strategies(self):
        checked = load(HERE / 'program.vive', library())
        for calls in ('inline', 'shared'):
            with self.subTest(calls=calls):
                core, mappings = export(checked, 'run', calls=calls)
                for acquisition in ('open_a', 'open_b', 'open_c', 'open_d'):
                    self.assertIn('call ' + acquisition + ' ', core)
                self.assertTrue(mappings)

    def test_loop_edges_preserve_all_live_owners(self):
        for row in json.loads((HERE / 'NEGATIVES.json').read_text())['cases']:
            provider = (instances.CountInstances().library(row['provider'])
                        if row['id'] == 'explicit-instance-two-owners' else library())
            with self.subTest(case=row['id']):
                if row['id'] in {'acquire-in-active-loop', 'explicit-instance-two-owners', 'fifth-counted-owner'}:
                    load(HERE / row['source'], provider)
                    continue
                with self.assertRaises(Diagnostic) as caught:
                    load(HERE / row['source'], provider)
                self.assertEqual(caught.exception.code, row['expected_diagnostic'])
                if 'message_contains' in row:
                    self.assertIn(row['message_contains'], caught.exception.message)

    def test_old_refusal_adoptions_preserve_the_exact_actors(self):
        adoption = json.loads((HERE / 'ADOPTION.json').read_text())
        self.assertEqual((HERE / adoption['copied_source']).read_text(), adoption['original_source'])
        checked = load(HERE / adoption['copied_source'], library())
        self.assertEqual(checked.api('probe')['functions']['probe']['result'], {'Result': ['Byte', 'Code']})
        old = adoption['additional_historical_adoptions'][0]
        self.assertEqual((HERE / old['copied_source']).read_text(), old['original_case']['files']['source.vive'])
        checked = load(HERE / old['copied_source'], resources.CountResourceSource().library())
        self.assertEqual(checked.api('run')['functions']['run']['result'], 'Report')

    def test_explicit_instance_control_preserves_public_result(self):
        boundary = json.loads((HERE / 'PRESERVED-BOUNDARIES.json').read_text())['explicit_control']
        checked = load(HERE / boundary['source'], instances.CountInstances().library(boundary['provider']))
        self.assertEqual(checked.api('run')['functions']['run']['result'], 'Count')

if __name__ == '__main__':
    unittest.main()
