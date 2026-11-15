"""Synthetic-provider Source controls; real provider and runtime are separate gates."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.compiler.frontend import Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.pattern_bindings import nodes
from surface.compiler.shared import emit_shared
from surface.tests.component.test_collection_instances import provider


HERE = Path(__file__).resolve().parents[1] / 'records/field-scopes'


class RecordFieldScopes(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / 'source.vive'
        self.source = (HERE / 'source.vive').read_text()
        self.packet = json.loads((HERE / 'CASES.json').read_text())

    def checked(self, source=None):
        self.path.write_text(self.source if source is None else source)
        return load(self.path, provider())

    def reject_actor(self, identity):
        actor = next(c for c in self.packet['static_controls'] if c['id'] == identity)
        self.assertEqual(self.source.count(actor['old']), 1)
        with self.assertRaises(Diagnostic) as caught:
            self.checked(self.source.replace(actor['old'], actor['new']))
        self.assertEqual(caught.exception.code, actor['expected_code'])

    def test_both_policies_keep_complete_scalar_result_api_and_both_emitters(self):
        checked = self.checked()
        for entry in ('keep', 'replace'):
            with self.subTest(entry=entry):
                expected = {'profile': 'scalar-0', 'module': 'scoped_field_replace',
                            'domains': {'Code': [0, 0], 'Flow': [0, 1], 'Wide': [0, 63]},
                            'functions': {entry: {'parameters': [['n', 'Wide'], ['force', 'Bool'],
                                                                ['flow', 'Flow']],
                                                  'result': {'Result': ['Wide', 'Code']}}}}
                wire = json.dumps(expected, sort_keys=True, separators=(',', ':')).encode()
                self.assertEqual(checked.api(entry), dict(expected, fingerprint=hashlib.sha256(wire).hexdigest()))
                for emit in (lambda: Emitter(checked).program_export(entry),
                             lambda: emit_shared(checked, entry)):
                    core, mapping = emit()
                    self.assertIn('call vector_drop<word> ', core)
                    self.assertTrue(mapping)

    def test_success_continuations_recheck_exact_root_field_and_payload_types(self):
        checked = self.checked()
        for entry, field, interval, kind in [('keep', 'left', (0, 1), 'Item'),
                                             ('replace', 'pair', (0, 2), checked.records['Pair'])]:
            with self.subTest(entry=entry):
                fn = checked.functions[entry]
                updates = [n for n in nodes(fn.body) if n.kind == 'field_assign']
                self.assertEqual(len(updates), 1)
                update = updates[0]
                state = next(b for b in fn.bindings if b.name == 'state')
                self.assertEqual((update.token.text, update.value.text), ('state', field))
                self.assertIs(update.binding, state)
                self.assertEqual(update.field_interval, interval)
                self.assertEqual(update.type.root().name, kind)
                self.assertEqual(update.children[0].kind, 'name')
                self.assertEqual(update.children[0].binding.type.root().name, kind)
                self.assertIsNot(update.children[0].binding, state)

    def test_parent_snapshot_retains_a_distinct_binding_and_exact_record_contract(self):
        checked = self.checked()
        for entry, record in [('keep', 'Pair'), ('replace', 'State')]:
            with self.subTest(entry=entry):
                fn = checked.functions[entry]
                state = next(b for b in fn.bindings if b.name == 'state')
                saved = next(b for b in fn.bindings if b.name == 'saved')
                self.assertIsNot(saved, state)
                self.assertIs(state.type.root().name, checked.records[record])
                # Prefix constructors must survive clean-to-raw syntax and final recheck.
                initial = next(n for n in nodes(fn.body) if n.kind == 'bind' and n.token.text == 'state')
                self.assertEqual(initial.children[0].kind, 'record')
                self.assertIs(saved.type.root().name, checked.records[record])
                snapshot = next(n for n in nodes(fn.body) if n.kind == 'bind' and n.token.text == 'saved')
                self.assertIs(snapshot.children[0].binding, state)
        # Behavioral snapshot isolation is checked against the frozen runtime7 oracle.

    def test_scalar_field_rejects_success_payload_of_wrong_bool_type(self):
        self.reject_actor('scalar-field-wrong-bool-type')

    def test_record_field_rejects_scalar_success_payload(self):
        self.reject_actor('record-field-wrong-scalar-type')

    def test_nested_postfix_propagation_stays_outside_complete_rhs_slice(self):
        self.reject_actor('nested-propagation-stays-excluded')

    def test_duplicate_pop_fault_admits_without_changing_public_api(self):
        fault = self.packet['admitted_fault']
        self.assertEqual(self.source.count(fault['old']), 1)
        original = self.checked()
        mutant = self.checked(self.source.replace(fault['old'], fault['new']))
        for entry in ('keep', 'replace'):
            self.assertEqual(original.api(entry), mutant.api(entry))
            self.assertTrue(Emitter(mutant).program_export(entry)[0])
            self.assertTrue(emit_shared(mutant, entry)[0])
        # Admission does not claim the runtime Ok7-versus-Err0 discrimination.
