"""Private product call-return Source checks; synthetic provider, runtime separate."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.authored_sites import AuthoredIndexError, _unavailable, index_authored
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tests.component.test_collection_instances import provider

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/call-returns'


class OwnedCallReturns(unittest.TestCase):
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

    def test_seven_frozen_contexts_admit_without_runtime_observations(self):
        self.assertEqual(len(self.packet['cases']), 7)
        self.assertEqual(self.packet['classification']['reused_histories'], 6)
        self.assertEqual(self.packet['classification']['additive_argument_timing_contexts'], 1)
        for direct in (False, True):
            model = self.checked(direct=direct)
            self.assertTrue(model._ownership_validated)
            self.assertEqual(model.api('run')['functions']['run']['result'], {'Result': ['Wide', 'Code']})
            for name, fn in model.functions.items():
                if name.split('.')[-1] not in ('relay', 'factory_relay'):
                    continue
                node, = fn.body
                value, = node.children
                self.assertEqual(node.kind, 'owned_return_call')
                self.assertEqual(value.kind, 'call')
                self.assertEqual(value.type.root().name, fn.result)
                self.assertIsNone(node.binding)
                self.assertIsNone(value.binding)
                self.assertEqual(len(fn.bindings), len(fn.params))
                self.assertEqual(sum(n is value for n in model.nodes), 1)

    def test_five_frozen_static_recipes(self):
        for row in self.packet['static_controls']:
            self.assertEqual(self.source.count(row['old']), 1)
            source = self.source.replace(row['old'], row['new']) + row.get('append', '')
            with self.subTest(actor=row['id']):
                self.refused(source, row['expected_code_forecast'])

    def test_scalar_inference_preserves_api_and_exact_callee_contract(self):
        source = self.source.replace('relay(take raw:Raw,tag:Meta,flow:Flow,gate:Wide)',
                                     'relay(take raw:Raw,tag,flow,gate)')
        source = source.replace('factory_relay(take child:Numbers,stamp:Meta,ready:Bool)',
                                'factory_relay(take child:Numbers,stamp,ready)')
        for direct in (False, True):
            model = self.checked(source, direct=direct)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))
            fn = next(fn for name, fn in model.functions.items() if name.split('.')[-1] == 'relay')
            self.assertEqual([str(t.root().name).split('.')[-1] for t in fn.parameter_types],
                             ['Raw', 'Meta', 'Flow', 'Wide'])

    def test_nested_owner_actual_and_ordinary_copy_remain_closed(self):
        self.refused(self.source.replace('convert_bundle(raw,tag,flow,guard_gate(gate,flow))',
                                        'convert_bundle(wrap(raw,tag,true),tag,flow,gate)'), 'S_RESOURCE')
        self.refused(self.source.replace('return consume(tagged);',
                                        'alias := tagged; return consume(alias);'), 'S_RESOURCE')

    def test_public_modes_and_owning_result_remain_closed(self):
        self.refused(self.source.replace('relay(take raw:Raw,', 'pub relay(take raw:Raw,'), 'S_VISIBILITY')
        for mode in ('edit', 'view'):
            self.refused(self.source.replace('relay(take raw:Raw,', f'relay({mode} raw:Raw,'), 'S_RESOURCE')
        self.refused(self.source.replace('gate:Wide)->Tagged {\n    return convert_bundle',
                                        'gate:Wide)->Result[Tagged,Code] {\n    return convert_bundle'),
                     'S_UNSUPPORTED')

    def test_admitted_routing_fault_same_api_without_behavior_credit(self):
        row = self.packet['admitted_fault']
        self.assertEqual(self.source.count(row['old']), 1)
        source = self.source.replace(row['old'], row['new'])
        for direct in (False, True):
            model = self.checked(source, direct=direct)
            self.assertTrue(model._ownership_validated)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))

    def test_authored_fact_profile_remains_unsupported(self):
        model = self.checked(direct=True)
        for name in ('relay', 'factory_relay'):
            self.assertEqual(_unavailable(model.functions[name]), 'unsupported-statement')
        # Provider-backed products remain outside the actual authored index too;
        # do not strip metadata or fabricate an ordinary-origin correspondence.
        with self.assertRaises(AuthoredIndexError) as caught:
            index_authored(self.source, model, source_name='source.vive')
        self.assertEqual(caught.exception.reason, 'profile')

    def test_both_emitters_keep_distinct_typed_outputs(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            for emit in (lambda: Emitter(model).program_export('run'), lambda: emit_shared(model, 'run')):
                core, mapping = emit()
                for product in model.owned_records.values():
                    self.assertIn('private resource ' + product.core_name + ' ', core)
                self.assertNotIn('drop box', core)
                self.assertTrue(mapping)


if __name__ == '__main__':
    unittest.main()
