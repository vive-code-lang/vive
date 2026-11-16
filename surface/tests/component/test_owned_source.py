"""Bounded Source wrapper checks with synthetic provider metadata; runtime separate."""
from pathlib import Path
import re
import unittest

from surface.tests.native import Diagnostic
from surface.tests.owned_wrapper_cases import WrapperCase, at, emitted, expression_types, product

HERE = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/source-candidate'


class OwnedSource(WrapperCase, unittest.TestCase):
    packet_dir = HERE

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
                self.assertEqual(set(wrapped.observation['records']), {'Bundle'})
                self.assertEqual(wrapped.observation['resources'], ['Numbers'])
                self.assertEqual(product(wrapped)['ownerNominal'], 'Numbers')

    def test_constructor_and_unpack_keep_distinct_nominal_bindings(self):
        types = expression_types(self.checked(direct=True), 'run')
        for phrase, word, kind in [(':= bundle;', 'bundle', 'Bundle'), ('pop(child)', 'child', 'Numbers'),
                                   ('Wide(stamp)', 'stamp', 'Meta'), ('if ready {', 'ready', 'Bool')]:
            self.assertEqual(types[at(self.source, phrase, word)], kind)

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
        self.checked(source)

    def test_using_scope_composition_remains_explicitly_closed(self):
        source = self.source + "\nextra()->Result[Done,Code] { using keep later := acquire(0); return Ok(0); }\n"
        with self.assertRaises(Diagnostic) as caught:
            self.checked(source)
        self.assertEqual(caught.exception.code, 'S_SCOPE')

    def test_both_emitters_pack_and_unpack_the_typed_wrapper(self):
        model = self.checked()
        name = product(model)['coreName']
        for core, mapping in emitted(model):
            self.assertIn('private resource ' + name + ' ', core)
            for opcode in ('pack', 'unpack'):
                self.assertRegex(core, rf'(?m)^\s*{opcode} \w+(?: \w+){{3}}$')
            self.assertNotIn('drop box', core)
            self.assertTrue(mapping)


if __name__ == '__main__':
    unittest.main()
