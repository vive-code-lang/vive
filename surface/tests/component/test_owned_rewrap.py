"""Exact-child rewrap Source controls; synthetic provider, no runtime observations."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tests.component.test_collection_instances import provider

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/rewrap'


class OwnedRewrap(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET / 'source.vive').read_text()
        self.packet = json.loads((PACKET / 'CASES.json').read_text())
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / 'source.vive'
        for name in ('Popen', 'run', 'check_output'):
            guard = patch.object(subprocess, name, side_effect=AssertionError('Source-only control'))
            guard.start()
            self.addCleanup(guard.stop)

    def checked(self, source=None, *, direct=False):
        source = self.source if source is None else source
        if direct:
            return Checked(source, provider())
        self.path.write_text(source)
        return load(self.path, provider())

    def refused(self, source, code):
        for direct in (False, True):
            with self.subTest(direct=direct), self.assertRaises(Diagnostic) as caught:
                self.checked(source, direct=direct)
            self.assertEqual(caught.exception.code, code)

    def test_six_frozen_contexts_admit_without_executing_histories(self):
        self.assertEqual(len(self.packet['cases']), 6)
        for direct in (False, True):
            model = self.checked(direct=direct)
            fn = next(fn for name, fn in model.functions.items() if name.split('.')[-1] == 'convert_bundle')
            source = model.owned_records[fn.parameter_types[0].root().name]
            result = model.owned_records[fn.result]
            self.assertNotEqual(source.name, result.name)
            self.assertNotEqual(source.core_name, result.core_name)
            self.assertEqual(source.owner_nominal, result.owner_nominal)
            self.assertEqual(source.terminal, result.terminal)
            self.assertEqual((len(source.metadata), len(result.metadata)), (2, 3))
            self.assertTrue(model._ownership_validated)
            self.assertEqual(model.api('run')['functions']['run']['result'], {'Result': ['Wide', 'Code']})

    def test_five_exact_frozen_static_recipes(self):
        for row in self.packet['static_controls']:
            self.assertEqual(self.source.count(row['old']), 1)
            source = self.source.replace(row['old'], row['new']) + row.get('append', '')
            with self.subTest(actor=row['id']):
                self.refused(source, row['expected_code_forecast'])

    def test_scalar_inference_keeps_entry_api_and_exact_owner_contract(self):
        source = self.source.replace('convert_bundle(take raw:Raw,tag:Meta,flow:Flow,gate:Wide)',
                                     'convert_bundle(take raw:Raw,tag,flow,gate)')
        for direct in (False, True):
            model = self.checked(source, direct=direct)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))
            fn = next(fn for name, fn in model.functions.items() if name.split('.')[-1] == 'convert_bundle')
            self.assertEqual([str(t.root().name).split('.')[-1] for t in fn.parameter_types],
                             ['Raw', 'Meta', 'Flow', 'Wide'])

    def test_no_copy_expression_return_or_unsettled_output(self):
        self.refused(self.source.replace('return consume(tagged);',
                                        'alias := tagged; return consume(alias);'), 'S_RESOURCE')
        self.refused(self.source.replace('return tagged;', 'return Tagged(child,stamp,ready,tag);'),
                     'S_RESOURCE')
        self.refused(self.source.replace('return consume(tagged);', 'return Err(0);'), 'S_RESOURCE')

    def test_edit_view_wrapped_results_and_multiple_owners_stay_closed(self):
        for mode in ('edit', 'view'):
            self.refused(self.source.replace('convert_bundle(take raw:', f'convert_bundle({mode} raw:'),
                         'S_RESOURCE')
        self.refused(self.source.replace('gate:Wide)->Tagged {', 'gate:Wide)->Result[Tagged,Code] {'),
                     'S_UNSUPPORTED')
        self.refused(self.source.replace('convert_bundle(take raw:Raw,',
                                        'convert_bundle(take raw:Raw,take extra:Raw,'), 'S_RESOURCE')

    def test_admitted_routing_fault_keeps_api_without_scoring_behavior(self):
        row = self.packet['admitted_fault']
        self.assertEqual(self.source.count(row['old']), 1)
        source = self.source.replace(row['old'], row['new'])
        for direct in (False, True):
            model = self.checked(source, direct=direct)
            self.assertTrue(model._ownership_validated)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))

    def test_both_emitters_keep_distinct_typed_products(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            for emit in (lambda: Emitter(model).program_export('run'), lambda: emit_shared(model, 'run')):
                core, mapping = emit()
                for product in model.owned_records.values():
                    self.assertIn('private resource ' + product.core_name + ' ', core)
                    self.assertIn('call ' + product.core_name + '_make ', core)
                self.assertNotIn('drop box', core)
                self.assertTrue(mapping)


if __name__ == '__main__':
    unittest.main()
