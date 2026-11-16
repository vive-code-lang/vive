"""Synthetic-provider Source controls; real provider and runtime are separate gates."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, declarations, export, load, request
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
                for emit in (lambda: export(checked, entry),
                             lambda: export(checked, entry, calls='shared')):
                    core, mapping = emit()
                    self.assertIn('call vector_drop<word> ', core)
                    self.assertTrue(mapping)

    def test_field_updates_use_the_success_payload_and_the_declared_field_type(self):
        program = self.checked()
        tree = declarations(self.source)
        for entry, record, field, kind, callee in [
            ('keep', 'Pair', 'left', 'Item', 'read'),
            ('replace', 'State', 'pair', 'Pair', 'read_pair'),
        ]:
            with self.subTest(entry=entry):
                body = tree[entry]['body']['statements']
                update, = (s for s in body if s['kind'] == 'assignField')
                self.assertEqual((update['name']['text'], update['field']['text']), ('state', field))
                self.assertEqual(update['value']['kind'], 'propagate')
                self.assertEqual(update['value']['arg']['name']['text'], callee)
                self.assertEqual(dict(program.observation['records'][record])[field], kind)
                self.assertEqual(program.functions[callee]['result']['Result'][0], kind)

    def test_snapshot_reads_the_parent_before_the_field_update(self):
        inspected = request('inspect', **self.checked().fields, observations=True)
        functions = declarations(self.source)
        for entry, record in [('keep', 'Pair'), ('replace', 'State')]:
            with self.subTest(entry=entry):
                body = functions[entry]['body']['statements']
                by_name = {s['name']['text']: s for s in body if s['kind'] == 'bind'}
                saved = by_name['saved']
                self.assertEqual(saved['value']['name']['text'], 'state')
                self.assertEqual(by_name['state']['value']['name']['text'], record)
                site = saved['value']['site']
                expr, = (e for e in inspected['functions'][entry]['expressions']
                         if (e['line'], e['column']) == (site['line'], site['column']))
                self.assertEqual(expr['type'], record)
                self.assertLess(body.index(saved), next(i for i, s in enumerate(body) if s['kind'] == 'assignField'))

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
            self.assertTrue(export(mutant, entry)[0])
            self.assertTrue(export(mutant, entry, calls='shared')[0])
        # Admission does not claim the runtime Ok7-versus-Err0 discrimination.
