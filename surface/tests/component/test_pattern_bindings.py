"""Frozen scalar binding admission/refusal contracts and independent holdouts."""
import json
from pathlib import Path
import tempfile
import unittest

from surface.tests.native import Diagnostic, Provider, check, export, load
from surface.tests.structured_support import type_name
from surface.tests.fixtures.providers import owner_interface, OWNED, OWNER_PREFIX

HERE = Path(__file__).resolve().parents[1] / 'pattern-bindings'


class PatternBindings(unittest.TestCase):
    def test_frozen_nonprovider_refusals(self):
        cases = json.loads((HERE / 'rejections.json').read_text())['cases']
        selected = [c for c in cases if 'provider_fixture' not in c]
        self.assertEqual(len(selected), 26)
        corrections = {c['id']:c for c in json.loads((HERE / 'setup-corrections.json').read_text())['corrections']}
        for case in selected:
            effective = corrections.get(case['id'], case)
            library = Provider(OWNED / 'library.vive', owner_interface()) if effective.get('provider_fixture') else None
            with self.subTest(case=case['id']), self.assertRaises(Diagnostic) as caught:
                check(effective['source'], library)
            expected = case['expected']['code']
            if case['id'] == 'qualified-pattern':
                review = json.loads((HERE / 'diagnostic-review.json').read_text())
                self.assertEqual(expected, review['original_expected'])
                expected = review['reviewed_expected']
            self.assertEqual(caught.exception.code, expected, case['id'])

    def test_frozen_program_and_admission_controls_lower_both_strategies(self):
        packet = json.loads((HERE / 'cases.json').read_text())
        checked = check((HERE / 'program.vive').read_text())
        for entry in packet['public_contract']['entries']:
            for emit in (export, lambda c, e: export(c, e, calls='shared')):
                text, mapping = emit(checked, entry)
                self.assertIn('proc surface_export ', text)
                self.assertTrue(mapping)
        corrections = {c['id']:c for c in json.loads((HERE / 'setup-corrections.json').read_text())['corrections']}
        for case in packet['admission_controls']:
            effective = corrections.get(case['id'], case)
            library = Provider(OWNED / 'library.vive', owner_interface()) if effective.get('provider_fixture') else None
            with self.subTest(case=case['id']):
                checked = check(effective['source'], library)
                export(checked, 'run')
                export(checked, 'run', calls='shared')

    def test_postimplementation_holdout_preserves_ambient_owner_obligation(self):
        source = OWNER_PREFIX + '''
          pub run()->Result[Value,Code] {
            match open_owner() {
              Err(e)=>{return Err(e);}
              Ok(h)=>{
                Ok(value):=read_owner(h) else {return Err(0);}
                match close_owner(h) {
                  Ok(_)=>{return Ok(value);}
                  Err(e)=>{return Err(e);}
                }
              }
            }
          }'''
        with self.assertRaises(Diagnostic) as caught:
            check(source, Provider(OWNED / 'library.vive', owner_interface()))
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('consume', caught.exception.message)

    def test_postimplementation_holdout_refuses_acquired_payload(self):
        source = OWNER_PREFIX + """
          pub run()->Result[Value,Code] {
            Ok(owner):=open_owner() else {return Err(0);}
            return Ok(0);
          }"""
        with self.assertRaises(Diagnostic) as caught:
            check(source, Provider(OWNED / 'library.vive', owner_interface()))
        self.assertEqual(caught.exception.code, 'S_RESOURCE')
        self.assertIn('pattern bindings', caught.exception.message)

    def test_postimplementation_flat_expression_depth_never_escapes_as_recursion(self):
        expression = '+'.join(['x']*400)
        sources = [
            f'module t; domain N=0..10; pub run(x:N)->N{{return {expression};}}',
            f'module t; domain N=0..10; sum R{{No,Yes(N)}} pub run(x:N,r:R)->N{{'
            f'Yes(n):=r else {{return {expression};}} return n;}}',
            f'module t; domain N=0..10; sum R{{No,Yes(N)}} helper(x,r:R)->N{{'
            f'Yes(n):=r else {{return {expression};}} return n;}} '
            'pub run(x:N,r:R)->N{return helper(x,r);}',
        ]
        for source in sources:
            with self.subTest(source=source[:90]), self.assertRaises(Diagnostic) as caught:
                check(source)
            self.assertEqual(caught.exception.code, 'S_LIMIT')

    def test_postimplementation_holdout_infers_inputs_and_resolves_else_import(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'types.vive').write_text('''module types;
              pub domain N=1..10; pub sum Read{Err,Ok(N)}
              pub fallback()->N{return 7;}''')
            path = root / 'entry.vive'
            path.write_text('''module entry; import types as t;
              chosen(read)->t.N {
                Ok(n):=read else {return t.fallback();}
                return n;
              }
              pub run(read:t.Read)->t.N{return chosen(read);}''')
            checked = load(path)
            self.assertEqual(type_name(checked.functions['chosen']['parameters'][0][1]), 'types.Read')
            self.assertEqual(set(checked.functions['chosen']['calls']), {'types.fallback'})
            for emit in (export, lambda c, e: export(c, e, calls='shared')):
                _, mapping = emit(checked, 'run')
                self.assertEqual({m['source'] for m in mapping}, {'entry.vive','types.vive'})

    def test_postimplementation_module_qualification_preserves_depth_diagnostic(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / 'types.vive').write_text('module types; pub domain N=0..10; pub sum R{No,Yes(N)}')
            path = root / 'entry.vive'
            expression = '+'.join(['x']*600)
            for body in (f'return {expression};',
                         f'Yes(n):=r else {{return {expression};}} return n;'):
                path.write_text('module entry; import types as t; pub run(x:t.N,r:t.R)->t.N{'+body+'}')
                with self.subTest(body=body[:70]), self.assertRaises(Diagnostic) as caught:
                    load(path)
                self.assertEqual(caught.exception.code, 'S_LIMIT')


if __name__ == '__main__': unittest.main()
