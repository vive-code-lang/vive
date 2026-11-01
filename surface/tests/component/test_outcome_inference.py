"""Frozen exact constraints, order independence and unchanged lowering."""
import json
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from compiler.frontend import Checked, Diagnostic, Emitter, Parser
from compiler.shared import emit_shared
from compiler.core_calls import CoreLibrary
from component.test_owned import interface, HERE as OWNER_FIXTURES, PREFIX as OWNER_PREFIX

HERE = Path(__file__).parents[1]/'inference/outcomes'


def reverse_functions(source):
    parser = Parser(source); _, _, functions = parser.parse()
    lines = [0, *[i+1 for i,c in enumerate(source) if c == '\n']]
    starts = []
    for fn in functions.values():
        index = next(i for i,t in enumerate(parser.tokens) if t is fn.token)
        token = parser.tokens[index - int(fn.public)]
        starts.append(lines[token.line-1]+token.column-1)
    chunks = [source[a:b] for a,b in zip(starts, starts[1:]+[len(source)])]
    return source[:starts[0]]+'\n'.join(reversed(chunks))


class PrivateOutcomeInference(unittest.TestCase):
    def test_frozen_acceptance_and_contracts_ignore_declaration_order(self):
        data = json.loads((HERE/'cases.json').read_text())
        for case in data['accepted']:
            with self.subTest(case=case['id']):
                first = Checked(case['source']); second = Checked(reverse_functions(case['source']))
                for name in first.functions:
                    self.assertEqual([k.root().name for k in first.functions[name].parameter_types],
                                     [k.root().name for k in second.functions[name].parameter_types])
                for checked in (first,second):
                    Emitter(checked).program_export(case['entry'])
                    emit_shared(checked,case['entry'])

    def test_frozen_refusals_remain_refusals_in_both_orders(self):
        for case in json.loads((HERE/'cases.json').read_text())['rejected']:
            sources = [case['source']]
            try: sources.append(reverse_functions(case['source']))
            except Diagnostic: pass  # Parser refusals have no function tree to reorder.
            for source in sources:
                with self.subTest(case=case['id'],source=source):
                    with self.assertRaises(Diagnostic) as caught: Checked(source)
                    self.assertEqual(caught.exception.code, case['diagnostic'])

    def test_176_case_program_emits_the_same_core_as_explicit_contracts(self):
        inferred = Checked((HERE/'program.vive').read_text())
        explicit = Checked((HERE.parents[1]/'parameters/program.vive').read_text())
        self.assertEqual(inferred.api(), explicit.api())
        reversed_source = Checked(reverse_functions((HERE/'program.vive').read_text()))
        self.assertEqual(inferred.api(), reversed_source.api())
        for name, fn in inferred.functions.items():
            self.assertEqual([k.root().name for k in fn.parameter_types],
                             [k.root().name for k in reversed_source.functions[name].parameter_types])
        for entry in ('combine','copy','nested','project','flip'):
            for emit in (lambda c,e:Emitter(c).program_export(e), emit_shared):
                with self.subTest(entry=entry,emit=emit):
                    self.assertEqual(emit(inferred,entry)[0], emit(explicit,entry)[0])

    def test_constructor_collision_does_not_invent_a_nominal_contract(self):
        source = '''module collision; domain N=0..3;
          sum A{Chosen(N)} sum B{Other(N)}
          Chosen(n:N)->B{return Other(n);}
          pass(x)->A{return x;}
          pub run()->A{return pass(Chosen(1));}'''
        for variant in (source, reverse_functions(source)):
            checked = Checked(variant)
            self.assertEqual(str(checked.functions['pass'].parameter_types[0].root().name), 'A')
            self.assertEqual(checked.calls['run'], {'pass'})

    def test_owner_arguments_and_owning_outcomes_are_not_inferred(self):
        for body, code in [
            ('ignore(x)->Value{return 0;} pub run()->Value{return ignore(open_owner());}', 'S_TYPE'),
            ('''ignore(x)->Value{return 0;} pub run()->Result[Done,Code]{
              match open_owner(){Err(e)=>{return Err(e);}Ok(h)=>{
                value:=ignore(h);return close_owner(h);}}}''', 'S_RESOURCE'),
        ]:
            with self.subTest(body=body):
                with self.assertRaises(Diagnostic) as caught:
                    Checked(OWNER_PREFIX+body, CoreLibrary(OWNER_FIXTURES/'library.vive',interface()))
                self.assertEqual(caught.exception.code, code)


if __name__ == '__main__': unittest.main()
