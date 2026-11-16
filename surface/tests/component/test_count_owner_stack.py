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

    def test_frozen_refusals_keep_their_specific_boundaries(self):
        for row in json.loads((HERE / 'NEGATIVES.json').read_text())['cases']:
            provider = (instances.CountInstances().library(row['provider'])
                        if row['id'] == 'explicit-instance-two-owners' else library())
            with self.subTest(case=row['id']):
                with self.assertRaises(Diagnostic) as caught:
                    load(HERE / row['source'], provider)
                self.assertEqual(caught.exception.code, row['expected_diagnostic'])
                if row['id'] == 'fifth-counted-owner':
                    self.assertIn('at most 4', caught.exception.message)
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

    def test_explicit_instance_control_keeps_its_one_owner_budget(self):
        boundary = json.loads((HERE / 'PRESERVED-BOUNDARIES.json').read_text())['explicit_control']
        checked = load(HERE / boundary['source'], instances.CountInstances().library(boundary['provider']))
        self.assertEqual(checked.api('run')['functions']['run']['result'], 'Count')

    def test_changing_owner_selection_rechecks_the_same_source_path(self):
        # The same two-owner body is legal with implicit ordinary bindings.
        # Selecting explicit provider bindings changes the allowed live-owner count.
        path = HERE / 'negative/explicit-instance-two-owners.vive'
        explicit = path.read_text()
        implicit = explicit.replace(' = open_reader;', ';').replace(' = close_reader;', ';')
        implicit = implicit.replace('finalize', 'close_reader')
        provider = instances.CountInstances().library(
            'surface/tests/resources/count-iteration/representations/providers/reader.vive')
        self.assertIn('probe', load(path, provider, source=implicit).api()['functions'])
        with self.assertRaises(Diagnostic) as caught:
            load(path, provider)
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('at most 1', caught.exception.message)

    def test_count_scope_keeps_one_owner_even_with_unmarked_acquisition(self):
        prefix = (HERE / 'program.vive').read_text().split('// Explicit scalar policy')[0]
        source = prefix + '''pub probe(limit:Count)->Result[Byte,Code] {
          using keep a := open_a();
          match open_b() {
            Err(e) => { closed_a := finish(a)?; return Err(e); }
            Ok(b) => {
              for i in 0..limit {}
              closed_b := finish(b)?;
              closed_a := finish(a)?;
              return Ok(0);
            }
          }
        }'''
        with self.assertRaises(Diagnostic) as caught:
            load(HERE / 'program.vive', library(), source=source)
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('at most 1', caught.exception.message)


if __name__ == '__main__':
    unittest.main()
