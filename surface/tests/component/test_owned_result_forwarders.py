"""Source-only carrier transfer controls; literal runtime histories are separate."""
import json
from pathlib import Path
import unittest

from surface.compiler.frontend import Emitter
from surface.compiler.pattern_bindings import nodes
from surface.compiler.shared import emit_shared
from surface.tests.component import test_owned_result_consumers as consumer_controls

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/result-forwarders'


class OwnedResultForwarders(unittest.TestCase):
    checked = consumer_controls.OwnedResultConsumers.checked
    refused = consumer_controls.OwnedResultConsumers.refused
    def setUp(self):
        consumer_controls.OwnedResultConsumers.setUp(self)
        self.source = (PACKET / 'source.vive').read_text()
        self.packet = json.loads((PACKET / 'CASES.json').read_text())

    def test_exact_named_input_return_is_a_single_owned_transfer(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            fn = model.functions['relay']
            self.assertTrue(model._ownership_validated)
            self.assertEqual(fn.result, fn.parameter_types[0].root().name)
            returned, = [n for n in nodes(fn.body) if n.kind == 'owned_return']
            self.assertIs(returned.children[0].binding, fn.bindings[0])
            plan = model.owned_results[fn.result]
            for emit in (lambda: Emitter(model).program_export('run'), lambda: emit_shared(model, 'run')):
                core, mapping = emit()
                self.assertIn('private variant ' + plan.core_name, core)
                self.assertTrue(mapping)
            self.assertEqual(model.api('run')['functions']['run'],
                             dict(parameters=self.packet['parameters'], result=self.packet['result']))

    def test_frozen_forwarding_misuse_recipes(self):
        for row in self.packet['static_controls']:
            with self.subTest(actor=row['id']):
                self.assertEqual(self.source.count(row['old']), 1)
                self.refused(self.source.replace(row['old'], row['new']) + row.get('append', ''),
                             row['expected_code_forecast'])

    def test_forwarder_cannot_return_a_call_or_rebuild_its_carrier(self):
        self.refused(self.source.replace('    return pending;',
                     '    return relay(pending,flow,gate);'), 'S_RESOURCE')
        self.refused(self.source.replace('    return pending;',
                     '    return Err(0);'), 'S_RESOURCE')

    def test_scalar_extra_inference_preserves_exact_carrier(self):
        source = self.source.replace('flow:Flow,gate:Wide)->Result[Bundle,Code]',
                                     'flow,gate)->Result[Bundle,Code]')
        for direct in (False, True):
            model = self.checked(source, direct)
            self.assertEqual([k.root().name for k in model.functions['relay'].parameter_types[1:]],
                             ['Flow', 'Wide'])

