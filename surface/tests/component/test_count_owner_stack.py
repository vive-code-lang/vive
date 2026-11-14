"""Counted ordinary owner admission; physical behavior has independent fixtures."""
import json
from pathlib import Path
import unittest

from surface.compiler.authored_sites import _checked_snapshot
from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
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
        self.assertTrue(checked.count_resource_profile)
        self.assertEqual(checked.count_resource_owner_limit, 4)
        Emitter(checked).program_export('run')
        emit_shared(checked, 'run')

    def test_frozen_refusals_keep_their_specific_boundaries(self):
        for row in json.loads((HERE / 'NEGATIVES.json').read_text())['cases']:
            provider = (instances.CountInstances().library(row['provider'])
                        if row['id'] == 'explicit-instance-two-owners' else library())
            with self.subTest(case=row['id']), self.assertRaises(Diagnostic) as caught:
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
        self.assertEqual(checked.count_resource_owner_limit, 4)
        old = adoption['additional_historical_adoptions'][0]
        self.assertEqual((HERE / old['copied_source']).read_text(), old['original_case']['files']['source.vive'])
        checked = load(HERE / old['copied_source'], resources.CountResourceSource().library())
        self.assertEqual(checked.count_resource_owner_limit, 4)

    def test_explicit_instance_control_keeps_its_one_owner_budget(self):
        boundary = json.loads((HERE / 'PRESERVED-BOUNDARIES.json').read_text())['explicit_control']
        checked = load(HERE / boundary['source'], instances.CountInstances().library(boundary['provider']))
        self.assertTrue(checked.count_resource_profile)
        self.assertEqual(checked.count_resource_owner_limit, 1)

    def test_changing_derived_budget_invalidates_checked_snapshot(self):
        checked = load(HERE / 'program.vive', library())
        snapshot = _checked_snapshot(checked)
        checked.count_resource_owner_limit = 1
        self.assertNotEqual(snapshot, _checked_snapshot(checked))

    def test_count_scope_keeps_one_owner_even_with_unmarked_acquisition(self):
        import tempfile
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
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'source.vive'
            path.write_text(source)
            with self.assertRaises(Diagnostic) as caught:
                load(path, library())
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('at most 1', caught.exception.message)


if __name__ == '__main__':
    unittest.main()
