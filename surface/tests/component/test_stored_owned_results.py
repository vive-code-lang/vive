"""Synthetic-provider Source checks; nine literal runtime histories run separately."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.authored_sites import AuthoredIndexError, _unavailable, index_authored
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.pattern_bindings import nodes
from surface.compiler.shared import emit_shared
from surface.tests.component.test_collection_instances import provider

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/result-stored'


class StoredOwnedResults(unittest.TestCase):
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

    def test_nine_histories_have_typed_fresh_storage_and_destructive_match(self):
        original = json.loads((PACKET.parent / 'result-candidate/CASES.json').read_text())
        self.assertEqual(self.packet['cases'][:7], original['cases'])
        self.assertEqual(len(self.packet['cases']), 9)
        self.assertEqual(self.packet['classification']['additive_histories'], 2)
        for direct in (False, True):
            model = self.checked(direct=direct)
            self.assertTrue(model._ownership_validated)
            body = list(nodes(model.functions['run'].body))
            pending, = [n for n in body if n.kind == 'bind' and n.token.text == 'pending']
            match, = [n for n in body if n.kind == 'owned_result_match']
            kind = pending.binding.type.root().name
            self.assertIn(kind, model._owned_result_kinds)
            self.assertEqual(pending.children[0].type.root().name, kind)
            self.assertEqual(pending.children[0].kind, 'call')
            self.assertEqual(match.children[0].kind, 'name')
            self.assertIs(match.children[0].binding, pending.binding)
            self.assertEqual(sum(n is pending.children[0] for n in model.nodes), 1)
            self.assertEqual(sum(n is match.children[0] for n in model.nodes), 1)
            arms = {a.token.text: a for a in match.value}
            self.assertEqual(arms['Ok'].binding[0].type.root().name, kind.ok)
            self.assertEqual(arms['Err'].binding[0].type.root().name, kind.err)
            self.assertNotIn(kind.ok, model.resources)
            self.assertEqual(model.api('run')['functions'], {'run': {'parameters': self.packet['parameters'], 'result': self.packet['result']}})

    def test_five_frozen_custody_refusals(self):
        for row in self.packet['static_controls']:
            self.assertEqual(self.source.count(row['old']), 1)
            with self.subTest(actor=row['id']):
                self.refused(self.source.replace(row['old'], row['new']), row['expected_code_forecast'])

    def test_annotation_does_not_enable_assignment_or_carrier_copy(self):
        annotated = self.source.replace('pending := make(', 'pending:Result[Bundle,Code] := make(')
        self.assertTrue(self.checked(annotated)._ownership_validated)
        self.refused(self.source.replace('    match pending {', '    pending = 0;\n    match pending {'), 'S_RESOURCE')
        # The explicit selected contract is fenced before the ordinary name-copy check.
        self.refused(self.source.replace('    match pending {', '    alias:Result[Bundle,Code] := pending;\n    match pending {'), 'S_UNSUPPORTED')

    def test_immediate_match_and_owner_free_error_wildcard_remain_admitted(self):
        immediate = (PACKET.parent / 'result-candidate/source.vive').read_text()
        for source in (immediate, self.source.replace('        Err(code) => { return Err(code); }\n        Ok(bundle)',
                                                    '        Err(_) => { return Err(0); }\n        Ok(bundle)')):
            for direct in (False, True):
                self.assertTrue(self.checked(source, direct)._ownership_validated)
        self.refused(self.source.replace('        Err(code) => { return Err(code); }\n        Ok(bundle)', '        Ok(bundle)'), 'S_MATCH')

    def test_propagation_public_selection_and_loop_matching_stay_closed(self):
        self.refused(self.source + '\npub propagate(n:Wide,flag:Bool,policy:Policy,flow:Flow)->Wide { pending := make(n,flag,policy,flow)?; return 0; }\n', 'S_RESULT')
        source = self.source.replace('    match pending {', '    while true { match pending {')
        self.refused(source.rsplit('}', 1)[0] + '}\n}\n', 'S_SCOPE')
        model = self.checked()
        with self.assertRaises(Diagnostic) as caught: model.host_entry('make')
        self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_authored_fact_profile_remains_closed(self):
        model = self.checked(direct=True)
        self.assertEqual(_unavailable(model.functions['run']), 'unsupported-statement')
        with self.assertRaises(AuthoredIndexError) as caught:
            index_authored(self.source, model, source_name='source.vive')
        self.assertEqual(caught.exception.reason, 'profile')

    def test_both_emitters_preserve_typed_carrier_and_scalar_entry(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            plan, = model.owned_results.values()
            for emit in (lambda: Emitter(model).program_export('run'), lambda: emit_shared(model, 'run')):
                core, mapping = emit()
                self.assertIn('private variant ' + plan.core_name + ' = Ok value:' + plan.product.core_name + ' | Err error:word', core)
                self.assertIn('match ', core)
                self.assertTrue(mapping)
