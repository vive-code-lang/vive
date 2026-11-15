"""Synthetic-provider Source admission; seven literal runtime cases run separately."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.pattern_bindings import nodes
from surface.compiler.shared import emit_shared
from surface.tests.component.test_collection_instances import provider

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/result-candidate'


class OwnedResultFactories(unittest.TestCase):
    def setUp(self):
        self.source = (PACKET / 'source.vive').read_text()
        self.packet = json.loads((PACKET / 'CASES.json').read_text())
        directory = tempfile.TemporaryDirectory(); self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / 'source.vive'
        for name in ('Popen', 'run', 'check_output'):
            guard = patch.object(subprocess, name, side_effect=AssertionError('Source-only control'))
            guard.start(); self.addCleanup(guard.stop)

    def checked(self, source=None, direct=False):
        source = self.source if source is None else source
        if direct: return Checked(source, provider())
        self.path.write_text(source)
        return load(self.path, provider())

    def refused(self, source, code):
        for direct in (False, True):
            with self.subTest(direct=direct), self.assertRaises(Diagnostic) as caught:
                self.checked(source, direct)
            self.assertEqual(caught.exception.code, code)

    def test_frozen_factory_and_immediate_match_keep_typed_arm_contracts(self):
        self.assertEqual(len(self.packet['cases']), 7)
        for direct in (False, True):
            model = self.checked(direct=direct)
            self.assertTrue(model._ownership_validated)
            factory = model.functions['make']; kind = factory.result
            self.assertIn(kind, model._owned_result_kinds)
            self.assertIn(kind.ok, model.owned_records)
            self.assertNotIn(kind.ok, model.resources)
            selected = [n for n in nodes(model.functions['run'].body) if n.kind == 'owned_result_match']
            self.assertEqual(len(selected), 1)
            arms = {a.token.text: a for a in selected[0].value}
            self.assertEqual(arms['Ok'].binding[0].type.root().name, kind.ok)
            self.assertEqual(arms['Err'].binding[0].type.root().name, 'Code')
            returns = [n for n in nodes(factory.body) if n.kind == 'owned_result_return']
            self.assertEqual({n.children[0].value for n in returns}, {'Ok', 'Err'})
            api = model.api('run')
            self.assertEqual(api['functions'], {'run': {'parameters': self.packet['parameters'], 'result': self.packet['result']}})
            self.assertFalse(any(api.get(k) for k in ('records', 'record_words', 'resources', 'sums')))

    def test_five_frozen_static_recipes(self):
        for actor in self.packet['static_controls']:
            self.assertEqual(self.source.count(actor['old']), 1)
            source = self.source.replace(actor['old'], actor['new']) + actor.get('append', '')
            with self.subTest(actor=actor['id']):
                if actor['id'] == 'stored-owning-result-not-selected':
                    # Historical S-RECORD-018 refused this at b826f28cc. The
                    # separately frozen stored-result profile now selects it.
                    for direct in (False, True):
                        self.assertTrue(self.checked(source, direct)._ownership_validated)
                else:
                    self.refused(source, actor['expected_code_forecast'])

    def test_private_factory_cannot_be_selected_as_a_native_entry(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            with self.assertRaises(Diagnostic) as caught:
                model.host_entry('make')
            self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_factory_visibility_body_and_scalar_input_boundary(self):
        self.refused(self.source.replace('make(n:Wide,', 'pub make(n:Wide,'), 'S_VISIBILITY')
        self.refused(self.source.replace('make(n:Wide,', 'make(n,'), 'S_SIGNATURE')
        self.refused(self.source.replace('make(n:Wide,', 'make(edit n:Wide,'), 'S_UNSUPPORTED')
        self.refused(self.source.replace('make(n:Wide,', 'make(take n:Numbers,'), 'S_UNSUPPORTED')
        self.refused(self.source.replace('make(n:Wide,', 'make(view n:Bytes,'), 'S_UNSUPPORTED')
        start, end = self.source.index('make('), self.source.index('\nconsume(')
        self.refused(self.source[:start] + 'make(n:Wide,flag:Bool,policy:Policy,flow:Flow)->Result[Bundle,Code];\n' + self.source[end:], 'S_UNSUPPORTED')

    def test_outcome_arms_require_exact_named_wrapper_and_exhaustive_match(self):
        self.refused(self.source.replace('return Ok(bundle);', 'return Ok(Bundle(child,0,false));'), 'S_RESOURCE')
        self.refused(self.source.replace('return Ok(bundle);', 'return Ok(n);'), 'S_TYPE')
        self.refused(self.source.replace('Ok(bundle) => {', 'Ok(_) => {'), 'S_RESOURCE')
        self.refused(self.source.replace('        Err(code) => { return Err(code); }\n        Ok(bundle)', '        Ok(bundle)'), 'S_MATCH')

    def test_error_payload_is_scalar_and_wildcard_does_not_discard_an_owner(self):
        self.refused(self.source.replace('return Ok(bundle);', 'return Err(bundle);'), 'S_RESOURCE')
        self.refused(self.source.replace('make(n:Wide,flag:Bool,policy:Policy,flow:Flow)->Result[Bundle,Code]',
                                        'make(n:Wide,flag:Bool,policy:Policy,flow:Flow)->Result[Bundle,Bundle]'), 'S_TYPE')
        source = self.source.replace('    match make(n,flag,policy,flow) {\n        Err(code) => { return Err(code); }',
                                     '    match make(n,flag,policy,flow) {\n        Err(_) => { return Err(0); }')
        self.assertTrue(self.checked(source)._ownership_validated)

    def test_factory_owning_outcome_propagation_and_loop_matching_stay_closed(self):
        self.refused(self.source + '\npub propagate(n:Wide,flag:Bool,policy:Policy,flow:Flow)->Wide { wrapped := make(n,flag,policy,flow)?; return 0; }\n', 'S_RESULT')
        source = self.source.replace('    match make(n,flag,policy,flow) {', '    while true { match make(n,flag,policy,flow) {')
        source = source.rsplit('}', 1)[0] + '}\n}\n'
        self.refused(source, 'S_SCOPE')

    def test_both_emitters_render_typed_owning_outcome_branches(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            plan, = model.owned_results.values()
            for emit in (lambda: Emitter(model).program_export('run'), lambda: emit_shared(model, 'run')):
                core, mapping = emit()
                self.assertIn('private variant ' + plan.core_name + ' = Ok value:' + plan.product.core_name + ' | Err error:word', core)
                self.assertIn('inject ', core)
                self.assertIn('match ', core)
                self.assertTrue(mapping)
