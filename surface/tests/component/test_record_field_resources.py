"""Synthetic-provider Source checks; real provider/Reference/native run separately."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.profiles import SourceProfile
from surface.compiler.shared import emit_shared
from surface.tests.component.test_collection_instances import provider


HERE = Path(__file__).resolve().parents[1] / 'records/field-resources'
LEXICAL = HERE.parents[1] / 'operations/whole_read/lexical/source/selector.vive'


class RecordFieldResources(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / 'source.vive'
        self.source = (HERE / 'source.vive').read_text()
        self.packet = json.loads((HERE / 'CASES.json').read_text())

    def checked(self, source=None):
        self.path.write_text(self.source if source is None else source)
        return load(self.path, provider())

    def reject(self, source, code):
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source)
        self.assertEqual(caught.exception.code, code)

    def actor(self, identity):
        row = next(c for c in self.packet['static_experiments'] if c['id'] == identity)
        if row['construction'] == 'append-to-source':
            return self.source + '\n' + row['source']
        self.assertEqual(row['construction'], 'replace-exactly-once-in-source')
        self.assertEqual(self.source.count(row['old']), 1)
        return self.source.replace(row['old'], row['new'])

    def test_both_scalar_entries_keep_complete_api_and_emit_in_both_modes(self):
        checked = self.checked()
        # Direct Checked uses the existing single-module unqualified API path.
        direct = Checked(self.source, provider())
        for entry, parameters in [('run', [['n', 'Wide'], ['flag', 'Bool'], ['flow', 'Flow']]),
                                  ('consumed', [['n', 'Wide'], ['flag', 'Bool']])]:
            with self.subTest(entry=entry):
                expected = {'profile': 'scalar-0', 'module': 'tick_actor',
                            'domains': {'Wide': [0, 63]},
                            'functions': {entry: {'parameters': parameters, 'result': 'Wide'}}}
                if entry == 'run':
                    expected['domains']['Flow'] = [0, 1]
                wire = json.dumps(expected, sort_keys=True, separators=(',', ':')).encode()
                self.assertEqual(direct.api(entry), dict(expected, fingerprint=hashlib.sha256(wire).hexdigest()))
                for emit in (lambda: Emitter(checked).program_export(entry),
                             lambda: emit_shared(checked, entry)):
                    core, mapping = emit()
                    self.assertIn('call vector_drop<word> ', core)
                    self.assertTrue(mapping)

    def test_frozen_use_after_take_rhs_is_refused(self):
        self.reject(self.actor('consumed-owner-on-field-rhs'), 'S_RESOURCE')

    def test_consumed_owner_cannot_hide_in_another_field_rhs(self):
        source = self.actor('consumed-owner-on-field-rhs')
        self.assertEqual(source.count('            popped := pop(owner);'), 1)
        source = source.replace('            popped := pop(owner);\n            closed := release(owner);',
                                '            state.pair = tick(owner,Item(n),flag);')
        self.reject(source, 'S_RESOURCE')

    def test_scope_marker_composition_stays_explicitly_closed(self):
        self.reject(self.actor('scope-sugar-stays-excluded'), 'S_SCOPE')

    def test_duplicate_effect_fault_admits_without_changing_either_public_api(self):
        fault = self.packet['admitted_fault']
        self.assertEqual(self.source.count(fault['replace']), 1)
        original = self.checked()
        mutant = self.checked(self.source.replace(fault['replace'], fault['with']))
        for entry in ('run', 'consumed'):
            self.assertEqual(original.api(entry), mutant.api(entry))
            self.assertTrue(Emitter(mutant).program_export(entry)[0])
            self.assertTrue(emit_shared(mutant, entry)[0])
        # This is admission only; the independent runtime must distinguish8/9.

    def test_readonly_view_graph_stays_outside_field_replacement(self):
        source = ('module readonly_field; domain N=0..9; record Pair{left:N;} '
                  'pub run(view input:Bytes)->N {value:=Pair(1);value.left=2;return value.left;}')
        with self.assertRaises(Diagnostic) as caught:
            Checked(source, source_profile=SourceProfile.READONLY_BYTES)
        self.assertEqual(caught.exception.code, 'S_UNSUPPORTED')

    def test_operation_unit_cannot_gain_an_ordinary_field_update_body(self):
        source = (LEXICAL.read_text() + '\ndomain N=0..9; record Pair{left:N;} '
                  'pub run()->N {value:=Pair(1);value.left=2;return value.left;}')
        self.reject(source, 'S_BODY_SCOPE')
