"""Source-only fresh owning propagation; frozen literal histories run separately."""
import json
from pathlib import Path
import unittest

from surface.compiler.frontend import Emitter, Diagnostic
from surface.compiler.pattern_bindings import nodes
from surface.compiler.shared import emit_shared
from surface.tests.component import test_owned_result_consumers as helpers

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/result-propagation'


class OwnedResultPropagation(unittest.TestCase):
    checked = helpers.OwnedResultConsumers.checked
    refused = helpers.OwnedResultConsumers.refused

    def setUp(self):
        helpers.OwnedResultConsumers.setUp(self)
        self.source = (PACKET / 'source.vive').read_text()
        self.packet = json.loads((PACKET / 'CASES.json').read_text())
        self.adoptions = json.loads((PACKET / 'ADOPTIONS.json').read_text())['controls']

    def test_fresh_propagation_selects_one_typed_owner(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            self.assertTrue(model._ownership_validated)
            node, = [n for n in nodes(model.functions['run'].body)
                      if n.kind == 'owned_result_propagate']
            self.assertEqual(node.type.root().name, 'Bundle')
            self.assertEqual(node.children[0].value, 'make')
            plan = model.owned_results[node.children[0].type.root().name]
            for emit in (lambda: Emitter(model).program_export('run'), lambda: emit_shared(model,'run')):
                core, mapping = emit()
                self.assertIn('private variant '+plan.core_name, core)
                self.assertTrue(mapping)
            self.assertEqual(model.api('run')['functions']['run'],
                             dict(parameters=self.packet['parameters'], result=self.packet['result']))

    def test_frozen_misuse_forecasts(self):
        for row in self.packet['static_controls']:
            with self.subTest(actor=row['id']):
                self.assertEqual(self.source.count(row['old']),1)
                self.refused(self.source.replace(row['old'],row['new'])+row.get('append',''),
                             self.adoptions.get(row['id'], {}).get('actual', row['expected_code_forecast']))

    def test_loop_propagation_cannot_escape_the_bounded_profile(self):
        self.refused(self.source.replace('    bundle := make(n,flag,policy,0)?;',
                     '    while flag { bundle := make(n,flag,policy,0)?; done := consume(bundle); }\n    bundle := make(n,flag,policy,0)?;'), 'S_SCOPE')

    def test_early_error_cannot_abandon_an_unrelated_taken_owner(self):
        source = self.source + """
refuse(n:Wide)->Result[Bundle,Code] { return Err(0); }
leak(take child:Numbers)->Result[Wide,Code] {
    bundle := refuse(0)?;
    closed := release(child);
    return consume(bundle);
}
"""
        for direct in (False, True):
            with self.subTest(direct=direct), self.assertRaises(Diagnostic) as caught:
                self.checked(source, direct)
            self.assertEqual(caught.exception.code, 'S_RESOURCE')
            self.assertIn('propagation can abandon a live owner', str(caught.exception))
