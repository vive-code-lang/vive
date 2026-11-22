"""Synthetic-provider Source admission; seven literal runtime cases run separately."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, export
from surface.tests.owned_wrapper_cases import WrapperCase, at, carrier, emitted, expression_types, product

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/result-candidate'


class OwnedResultFactories(WrapperCase, unittest.TestCase):
    packet_dir = PACKET

    def test_frozen_factory_and_immediate_match_keep_typed_arm_contracts(self):
        self.assertEqual(len(self.packet['cases']), 7)
        for direct in (False, True):
            model = self.checked(direct=direct)
            kind = {'Result': ['Bundle', 'Code']}
            self.assertEqual(model.functions['make']['result'], kind)
            self.assertNotIn('Bundle', model.observation['resources'])
            run = expression_types(model, 'run')
            start = self.source.index('pub run(')
            for snippet, word, expected in [('match make(', 'make', kind), ('return consume(bundle)', 'bundle', 'Bundle'),
                                            ('return Err(code)', 'code', 'Code')]:
                self.assertEqual(run[at(self.source, snippet, word, start=start)], expected)
            factory = expression_types(model, 'make')
            for snippet, word in [('return Ok(bundle)', 'Ok'), ('return Err(0)', 'Err')]:
                self.assertEqual(factory[at(self.source, snippet, word)], kind)
            self.assert_entry(model)
            self.assertFalse(any(model.api('run').get(k) for k in ('records', 'record_words', 'resources', 'sums')))

    def test_five_frozen_static_recipes(self):
        for actor in self.packet['static_controls']:
            self.assertEqual(self.source.count(actor['old']), 1)
            source = self.source.replace(actor['old'], actor['new']) + actor.get('append', '')
            with self.subTest(actor=actor['id']):
                if actor['id'] == 'stored-owning-result-not-selected':
                    # Historical S-RECORD-018 refused this at b826f28cc. The
                    # separately frozen stored-result profile now selects it.
                    for direct in (False, True):
                        self.checked(source, direct)
                else:
                    self.refused(source, actor['expected_code_forecast'])

    def test_private_factory_cannot_be_selected_as_a_native_entry(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            with self.assertRaises(Diagnostic) as caught:
                export(model, 'make')
            self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_factory_visibility_body_and_scalar_input_boundary(self):
        self.refused(self.source.replace('make(n:Wide,', 'pub make(n:Wide,'), 'S_VISIBILITY')
        self.checked(self.source.replace('make(n:Wide,', 'make(n,'))
        self.refused(self.source.replace('make(n:Wide,', 'make(edit n:Wide,'), 'S_RESOURCE')
        self.refused(self.source.replace('make(n:Wide,', 'make(take n:Numbers,'), 'S_TYPE')
        with self.assertRaises(Diagnostic) as caught:
            self.checked(self.source.replace('make(n:Wide,', 'make(view n:Bytes,'))
        self.assertEqual(caught.exception.code, 'S_VIEW')
        start, end = self.source.index('make('), self.source.index('\nconsume(')
        self.refused(self.source[:start] + 'make(n:Wide,flag:Bool,policy:Policy,flow:Flow)->Result[Bundle,Code];\n' + self.source[end:], 'S_UNSUPPORTED')

    def test_outcome_arms_require_exact_named_wrapper_and_exhaustive_match(self):
        self.refused(self.source.replace('return Ok(bundle);', 'return Ok(Bundle(child,0,false));'), 'S_RESOURCE')
        self.refused(self.source.replace('return Ok(bundle);', 'return Ok(n);'), 'S_TYPE')
        self.refused(self.source.replace('Ok(bundle) => {', 'Ok(_) => {'), 'S_NAME')
        self.refused(self.source.replace('        Err(code) => { return Err(code); }\n        Ok(bundle)', '        Ok(bundle)'), 'S_MATCH')

    def test_error_payload_is_scalar_and_wildcard_does_not_discard_an_owner(self):
        self.refused(self.source.replace('return Ok(bundle);', 'return Err(bundle);'), 'S_TYPE')
        self.refused(self.source.replace('make(n:Wide,flag:Bool,policy:Policy,flow:Flow)->Result[Bundle,Code]',
                                        'make(n:Wide,flag:Bool,policy:Policy,flow:Flow)->Result[Bundle,Bundle]'), 'S_TYPE')
        source = self.source.replace('    match make(n,flag,policy,flow) {\n        Err(code) => { return Err(code); }',
                                     '    match make(n,flag,policy,flow) {\n        Err(_) => { return Err(0); }')
        self.checked(source)

    def test_factory_owning_outcome_propagation_and_loop_matching_stay_closed(self):
        self.refused(self.source + '\npub propagate(n:Wide,flag:Bool,policy:Policy,flow:Flow)->Wide { wrapped := make(n,flag,policy,flow)?; return 0; }\n', 'S_RESULT')
        source = self.source.replace('    match make(n,flag,policy,flow) {', '    while true { match make(n,flag,policy,flow) {')
        source = source.rsplit('}', 1)[0] + '}\n}\n'
        self.refused(source, 'S_RETURN')

    def test_both_emitters_render_typed_owning_outcome_branches(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            for core, mapping in emitted(model):
                carrier(core, product(model)['coreName'])
                self.assertIn('inject ', core)
                self.assertIn('match ', core)
                self.assertTrue(mapping)
