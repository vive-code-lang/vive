"""Bounded Source wrapper checks with synthetic provider metadata; runtime separate."""
import json
from pathlib import Path
import re
import tempfile
import unittest

from surface.compiler.frontend import Checked, Diagnostic, Emitter
from surface.compiler.modules import load
from surface.compiler.shared import emit_shared
from surface.tests.component.test_collection_instances import provider

HERE = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/source-candidate'


class OwnedSource(unittest.TestCase):
    def setUp(self):
        self.source = (HERE / 'source.vive').read_text()
        self.packet = json.loads((HERE / 'CASES.json').read_text())
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.path = Path(directory.name) / 'source.vive'

    def checked(self, source=None, *, direct=False):
        source = self.source if source is None else source
        if direct:
            return Checked(source, provider())
        self.path.write_text(source)
        return load(self.path, provider())

    def actor(self, row):
        if 'append' in row:
            return self.source + row['append']
        self.assertEqual(self.source.count(row['old']), 1)
        return self.source.replace(row['old'], row['new'])

    def test_frozen_static_actors_reject_in_direct_and_normal_loader(self):
        for row in self.packet['static_controls']:
            for direct in (False, True):
                with self.subTest(actor=row['id'], direct=direct):
                    with self.assertRaises(Diagnostic) as caught:
                        self.checked(self.actor(row), direct=direct)
                    self.assertEqual(caught.exception.code, row['expected_code_forecast'])

    def test_private_wrapper_keeps_existing_scalar_outcome_api(self):
        control = self.source.replace('record Bundle { data:Numbers; stamp:Meta; ready:Bool; }', '')
        control = control.replace('bundle := Bundle(owner,Meta(n),flag);\n                    (child,stamp,ready) := bundle;',
                                  'stamp := Meta(n); ready := flag;')
        control = re.sub(r'\bchild\b', 'owner', control)
        for direct in (False, True):
            with self.subTest(direct=direct):
                wrapped = self.checked(direct=direct)
                old = self.checked(control, direct=direct)
                self.assertEqual(wrapped.api('run'), old.api('run'))
                self.assertEqual(len(wrapped.owned_records), 1)
                self.assertFalse(wrapped.records)
                self.assertNotIn(next(iter(wrapped.owned_records)), wrapped.resources)

    def test_constructor_and_unpack_keep_distinct_nominal_bindings(self):
        model = self.checked(direct=True)
        bindings = {binding.name: binding.type.root().name for binding in model.functions['run'].bindings}
        self.assertEqual({n: bindings[n] for n in ('bundle', 'child', 'stamp', 'ready')},
                         dict(bundle='Bundle', child='Numbers', stamp='Meta', ready='Bool'))

    def test_implicit_abandonment_and_owner_wildcard_refuse(self):
        cases = [self.source.replace('(child,stamp,ready) := bundle;', '(_,stamp,ready) := bundle;'),
                 self.source.replace('(child,stamp,ready) := bundle;', 'return Ok(0);')]
        for source in cases:
            with self.subTest(source=source):
                with self.assertRaises(Diagnostic):
                    self.checked(source, direct=True)

    def test_metadata_helper_cannot_consume_constructor_owner(self):
        source = self.source.replace('Bundle(owner,Meta(n),flag)', 'Bundle(owner,eat(owner),flag)')
        source += '\neat(take child:Numbers)->Meta { closed := release(child); return 0; }\n'
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source)
        self.assertEqual(caught.exception.code, 'S_RESOURCE')

    def test_finalizer_named_keep_is_not_a_scope_marker(self):
        source = self.source.replace('using discard;', 'using keep;').replace('discard(take', 'keep(take')
        self.assertTrue(self.checked(source)._ownership_validated)

    def test_using_scope_composition_remains_explicitly_closed(self):
        source = self.source + "\nextra()->Result[Done,Code] { using keep later := acquire(0); return Ok(0); }\n"
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source)
        self.assertEqual(caught.exception.code, 'S_SCOPE')

    def test_both_emitters_use_typed_wrapper_workers(self):
        model = self.checked()
        product, = model.owned_records.values()
        for emit in (lambda: Emitter(model).program_export('run'), lambda: emit_shared(model, 'run')):
            with self.subTest(emit=emit):
                core, mapping = emit()
                self.assertIn('private resource ' + product.core_name + ' ', core)
                self.assertIn('call ' + product.core_name + '_make ', core)
                self.assertIn('call ' + product.core_name + '_unpack ', core)
                self.assertNotIn('drop box', core)
                self.assertTrue(mapping)


if __name__ == '__main__':
    unittest.main()
