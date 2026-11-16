"""Synthetic-provider Source checks; nine literal runtime histories run separately."""
from pathlib import Path
import json
import unittest

from surface.tests.native import Diagnostic, export, request
from surface.tests.owned_wrapper_cases import WrapperCase, at, carrier, emitted, expression_types, product

PACKET = Path(__file__).resolve().parents[1] / 'records/owned-wrappers/result-stored'


class StoredOwnedResults(WrapperCase, unittest.TestCase):
    packet_dir = PACKET

    def test_nine_histories_have_typed_fresh_storage_and_destructive_match(self):
        original = json.loads((PACKET.parent / 'result-candidate/CASES.json').read_text())
        self.assertEqual(self.packet['cases'][:7], original['cases'])
        self.assertEqual(len(self.packet['cases']), 9)
        self.assertEqual(self.packet['classification']['additive_histories'], 2)
        for direct in (False, True):
            model = self.checked(direct=direct)
            kind = {'Result': ['Bundle', 'Code']}
            types = expression_types(model, 'run')
            start = self.source.index('pub run(')
            for phrase, word, expected in [('pending := make(', 'make', kind), ('match pending', 'pending', kind),
                                           ('return Err(code)', 'code', 'Code'), ('consume(bundle)', 'bundle', 'Bundle')]:
                self.assertEqual(types[at(self.source, phrase, word, start=start)], expected)
            self.assertNotIn('Bundle', model.observation['resources'])
            self.assert_entry(model)

    def test_five_frozen_custody_refusals(self):
        for row in self.packet['static_controls']:
            self.assertEqual(self.source.count(row['old']), 1)
            with self.subTest(actor=row['id']):
                self.refused(self.source.replace(row['old'], row['new']), row['expected_code_forecast'])

    def test_annotation_does_not_enable_assignment_or_carrier_copy(self):
        annotated = self.source.replace('pending := make(', 'pending:Result[Bundle,Code] := make(')
        self.checked(annotated)
        self.refused(self.source.replace('    match pending {', '    pending = 0;\n    match pending {'), 'S_RESOURCE')
        # The explicit selected contract is fenced before the ordinary name-copy check.
        self.refused(self.source.replace('    match pending {', '    alias:Result[Bundle,Code] := pending;\n    match pending {'), 'S_UNSUPPORTED')

    def test_immediate_match_and_owner_free_error_wildcard_remain_admitted(self):
        immediate = (PACKET.parent / 'result-candidate/source.vive').read_text()
        for source in (immediate, self.source.replace('        Err(code) => { return Err(code); }\n        Ok(bundle)',
                                                    '        Err(_) => { return Err(0); }\n        Ok(bundle)')):
            for direct in (False, True):
                self.checked(source, direct)
        self.refused(self.source.replace('        Err(code) => { return Err(code); }\n        Ok(bundle)', '        Ok(bundle)'), 'S_MATCH')

    def test_propagation_public_selection_and_loop_matching_stay_closed(self):
        self.refused(self.source + '\npub propagate(n:Wide,flag:Bool,policy:Policy,flow:Flow)->Wide { pending := make(n,flag,policy,flow)?; return 0; }\n', 'S_RESULT')
        source = self.source.replace('    match pending {', '    while true { match pending {')
        self.refused(source.rsplit('}', 1)[0] + '}\n}\n', 'S_SCOPE')
        model = self.checked()
        with self.assertRaises(Diagnostic) as caught: export(model, 'make')
        self.assertEqual(caught.exception.code, 'S_ENTRY')

    def test_authored_match_names_the_stored_carrier(self):
        report = request('authoring-sites', **self.checked().fields)
        run = [row for row in report['statements'] if row['function']['name'] == 'run']
        line, column = at(self.source, 'match pending', 'match')
        match, = [site for site in run if site['head_span'][:2] == [line, column]]
        self.assertEqual(match['visible']['pending']['name'], 'pending')

    def test_both_emitters_preserve_typed_carrier_and_scalar_entry(self):
        for direct in (False, True):
            model = self.checked(direct=direct)
            for core, mapping in emitted(model):
                carrier(core, product(model)['coreName'])
                self.assertIn('match ', core)
                self.assertTrue(mapping)
