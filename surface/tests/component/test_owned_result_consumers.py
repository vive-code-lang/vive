"""Synthetic-provider admission only; ten literal consumer histories run separately."""
import json
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from surface.compiler.authored_sites import _unavailable
from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.pattern_bindings import nodes
from surface.compiler.shared import emit_shared
from surface.tests.component.test_collection_instances import provider

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/result-consumers'


class OwnedResultConsumers(unittest.TestCase):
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

    def test_ten_literal_contexts_admit_exact_taken_carrier_without_public_layout(self):
        self.assertEqual(len(self.packet['cases']), 10)
        for direct in (False, True):
            model = self.checked(direct=direct)
            self.assertTrue(model._ownership_validated)
            fn = model.functions['settle']; kind = fn.parameter_types[0].root().name
            self.assertIn(fn.name, model._owned_result_consumers)
            self.assertIn(kind, model._owned_result_kinds)
            self.assertEqual(fn.modes['pending'], 'take')
            self.assertEqual(kind, model.functions['make'].result)
            match, = [n for n in nodes(fn.body) if n.kind == 'owned_result_match']
            self.assertIs(match.children[0].binding, fn.bindings[0])
            call = model.functions['run'].body[-1].children[0]
            self.assertEqual(call.value, 'settle')
            self.assertEqual(call.children[0].kind, 'name')
            self.assertEqual(call.children[0].type.root().name, kind)
            self.assertEqual(call.children[2].kind, 'call')
            api = model.api('run')
            self.assertEqual(api['functions'], {'run': {'parameters': self.packet['parameters'], 'result': self.packet['result']}})
            self.assertFalse(any(api.get(k) for k in ('records', 'record_words', 'resources', 'sums')))
            self.assertEqual(_unavailable(fn), 'unsupported-statement')
            with self.assertRaises(Diagnostic) as caught: model.host_entry('settle')
            self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_six_frozen_static_recipes(self):
        for row in self.packet['static_controls']:
            self.assertEqual(self.source.count(row['old']), 1)
            with self.subTest(actor=row['id']):
                self.refused(self.source.replace(row['old'], row['new']) + row.get('append', ''), row['expected_code_forecast'])

    def test_consumer_parameter_selects_carrier_even_without_a_factory(self):
        source = self.source[:self.source.index('make(')] + self.source[self.source.index('consume('):]
        source = source[:source.index('pub run(')] + 'pub run(n:Wide,flag:Bool,policy:Policy,flow:Flow)->Result[Wide,Code] { return Ok(0); }\n'
        for direct in (False, True):
            model = self.checked(source, direct)
            self.assertNotIn('make', model.functions)
            kind = model.functions['settle'].parameter_types[0].root().name
            self.assertIn(kind, model.owned_results)
            self.assertIn('settle', model._owned_result_consumers)

    def test_modes_multiple_carriers_and_non_scalar_extras_remain_closed(self):
        for mode in ('edit', 'view'):
            self.refused(self.source.replace('settle(take pending:', f'settle({mode} pending:'), 'S_RESOURCE')
        self.refused(self.source.replace('settle(take pending:Result[Bundle,Code],', 'settle(take pending:Result[Bundle,Code],take other:Result[Bundle,Code],'), 'S_RESOURCE')
        self.refused(self.source.replace('flow:Flow,gate:Wide)->Result[Wide,Code]', 'flow:Result[Wide,Code],gate:Wide)->Result[Wide,Code]'), 'S_UNSUPPORTED')
        self.refused(self.source.replace('flow:Flow,gate:Wide)->Result[Wide,Code]', 'flow:Flow,take gate:Numbers)->Result[Wide,Code]'), 'S_UNSUPPORTED')
        self.refused(self.source.replace('flow:Flow,gate:Wide)->Result[Wide,Code]', 'flow:Flow,gate:Wide)->Bundle'), 'S_UNSUPPORTED')
        self.refused(self.source.replace('settle(take pending:Result[Bundle,Code]', 'settle(take pending:Result[Bundle,Bundle]'), 'S_TYPE')

    def test_scalar_extra_inference_preserves_shape_but_rejects_inferred_record(self):
        source = self.source.replace('settle(take pending:Result[Bundle,Code],flow:Flow,gate:Wide)', 'settle(take pending:Result[Bundle,Code],flow,gate)')
        for direct in (False, True):
            model = self.checked(source, direct)
            self.assertEqual(model.api('run'), self.checked(direct=direct).api('run'))
            self.assertEqual([k.root().name for k in model.functions['settle'].parameter_types[1:]], ['Flow', 'Wide'])
        source = self.source.replace('flow:Flow,gate:Wide)->Result[Wide,Code]', 'flow:Flow,gate:Wide,extra)->Result[Wide,Code]').replace('settle(pending,flow,call_gate(n,flow))', 'settle(pending,flow,call_gate(n,flow),Pair(n))')
        self.refused(source + '\nrecord Pair { value:Wide; }\n', 'S_UNSUPPORTED')

    def test_factory_scalar_input_policy_and_stored_controls_remain_admitted(self):
        for directory in ('result-candidate', 'result-stored'):
            source = (PACKET.parent / directory / 'source.vive').read_text()
            self.assertTrue(self.checked(source)._ownership_validated)
        self.refused(self.source.replace('make(n:Wide,', 'make(n:Result[Bundle,Code],'), 'S_UNSUPPORTED')
        self.refused(self.source.replace('make(n:Wide,', 'make(n,'), 'S_SIGNATURE')

    def test_both_emitters_use_one_typed_carrier_parameter(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            kind = model.functions['settle'].parameter_types[0].root().name
            plan = model.owned_results[kind]
            for emit in (lambda: Emitter(model).program_export('run'), lambda: emit_shared(model, 'run')):
                core, mapping = emit()
                self.assertIn('private variant ' + plan.core_name, core)
                self.assertTrue(mapping)
            core, _ = emit_shared(model, 'run')
            header, = [line for line in core.splitlines() if line.startswith('proc ') and re.search(r'\bv\d+:'+re.escape(plan.core_name)+r'\b', line)]
            formal = re.search(r'\b(v\d+):'+re.escape(plan.core_name)+r'\b', header).group(1)
            self.assertNotIn(formal, header.split(' ok ',1)[1].split(' err ',1)[0].split())
            self.assertNotIn(formal, header.split(' err ',1)[1].split())
