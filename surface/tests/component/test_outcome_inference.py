"""Frozen exact constraints, order independence and unchanged lowering."""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, Provider, check, export
from surface.tests.structured_support import type_name
from surface.tests.fixtures.sources import reverse_functions

from surface.tests.fixtures.providers import owner_interface as interface, OWNED as OWNER_FIXTURES, OWNER_PREFIX as OWNER_PREFIX

HERE = Path(__file__).parents[1]/'inference/outcomes'


class PrivateOutcomeInference(unittest.TestCase):
    def test_frozen_acceptance_and_contracts_ignore_declaration_order(self):
        data = json.loads((HERE/'cases.json').read_text())
        for case in data['accepted']:
            with self.subTest(case=case['id']):
                first = check(case['source']); second = check(reverse_functions(case['source']))
                for name in first.functions:
                    self.assertEqual([type_name(ty) for _, ty in first.functions[name]['parameters']],
                                     [type_name(ty) for _, ty in second.functions[name]['parameters']])
                for checked in (first,second):
                    export(checked, case['entry'])
                    export(checked, case['entry'], calls='shared')

    def test_frozen_refusals_remain_refusals_in_both_orders(self):
        for case in json.loads((HERE/'cases.json').read_text())['rejected']:
            sources = [case['source']]
            try: sources.append(reverse_functions(case['source']))
            except Diagnostic: pass  # Parser refusals have no function tree to reorder.
            for source in sources:
                with self.subTest(case=case['id'],source=source):
                    with self.assertRaises(Diagnostic) as caught: check(source)
                    self.assertEqual(caught.exception.code, case['diagnostic'])

    def test_176_case_program_emits_the_same_core_as_explicit_contracts(self):
        inferred = check((HERE/'program.vive').read_text())
        explicit = check((HERE.parents[1]/'parameters/program.vive').read_text())
        self.assertEqual(inferred.api(), explicit.api())
        reversed_source = check(reverse_functions((HERE/'program.vive').read_text()))
        self.assertEqual(inferred.api(), reversed_source.api())
        for name, fn in inferred.functions.items():
            self.assertEqual([type_name(ty) for _, ty in fn['parameters']],
                             [type_name(ty) for _, ty in reversed_source.functions[name]['parameters']])
        for entry in ('combine','copy','nested','project','flip'):
            for emit in (export, lambda c, e: export(c, e, calls='shared')):
                with self.subTest(entry=entry,emit=emit):
                    self.assertEqual(emit(inferred,entry)[0], emit(explicit,entry)[0])

    def test_constructor_collision_does_not_invent_a_nominal_contract(self):
        source = '''module collision; domain N=0..3;
          sum A{Chosen(N)} sum B{Other(N)}
          Chosen(n:N)->B{return Other(n);}
          pass(x)->A{return x;}
          pub run()->A{return pass(Chosen(1));}'''
        for variant in (source, reverse_functions(source)):
            checked = check(variant)
            self.assertEqual(type_name(checked.functions['pass']['parameters'][0][1]), 'A')
            self.assertEqual(set(checked.functions['run']['calls']), {'pass'})

    def test_owner_arguments_and_owning_outcomes_are_not_inferred(self):
        for body, code in [
            ('ignore(x)->Value{return 0;} pub run()->Value{return ignore(open_owner());}', 'S_TYPE'),
            ('''ignore(x)->Value{return 0;} pub run()->Result[Done,Code]{
              match open_owner(){Err(e)=>{return Err(e);}Ok(h)=>{
                value:=ignore(h);return close_owner(h);}}}''', 'S_RESOURCE'),
        ]:
            with self.subTest(body=body):
                with self.assertRaises(Diagnostic) as caught:
                    check(OWNER_PREFIX+body, Provider(OWNER_FIXTURES/'library.vive',interface()))
                self.assertEqual(caught.exception.code, code)


if __name__ == '__main__': unittest.main()
