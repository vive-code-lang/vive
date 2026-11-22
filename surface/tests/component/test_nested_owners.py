"""Independent nested-owner admission contracts; native events are separate."""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, Provider, check, export


HERE = Path(__file__).parents[1] / 'resources/nested'


def interface():
    def formal(name, ty, occupancy):
        return dict(name=name, ty=ty, loanFrom=None, **dict(zip(('entry','ok','err'),occupancy)))
    owner={'kind':'nominal','name':'Lease','arguments':[]}
    procs=[]
    for name, state in [('open_outer',(False,True,False)), ('open_inner',(False,True,False)),
                        ('read',(True,True,True)), ('finish',(True,False,False))]:
        procs.append(dict(name=name,params=[],keyParams=[],orderParams=[],formals=[
            formal('owner',owner,state),formal('data',{'kind':'word'},(False,True,True))]))
    return dict(procedures=procs,nominals=[dict(name='Lease',params=[],hostOwned=False,
        resource=True,constructible=False,anchor=None,fields=[])])


def checked(source):
    return check(source,Provider(HERE/'library.vive',interface()))


class NestedOwnerContracts(unittest.TestCase):
    def test_frozen_source_and_both_emitters_accept_two_nested_owners(self):
        program=checked((HERE/'program.vive').read_text())
        export(program, 'run');export(program, 'run', calls="shared")

    def test_frozen_refusals_and_explicit_third_owner_adoption(self):
        adoption = json.loads((HERE.parent/'stack-four/ADOPTION.json').read_text())['adoptions'][0]
        for case in json.loads((HERE/'rejections.json').read_text())['cases']:
            if case['id'] == adoption['original_case']['id']:
                self.assertEqual(case, adoption['original_case'])
                program = checked(case['source'])
                export(program, 'run'); export(program, 'run', calls="shared")
                continue  # Source-only adoption; the old observer has only two files.
            if case['id'] == 'acquiring-helper-with-live-caller-owner':
                checked(case['source'])
                continue
            with self.subTest(case=case['id']):
                with self.assertRaises(Diagnostic) as caught:
                    checked(case['source'])
                self.assertEqual(caught.exception.code, case['diagnostic'])
                if case['id'] == 'outer-before-inner':
                    self.assertIn('innermost', caught.exception.message)

    def test_outer_edit_helper_is_legal_while_inner_is_live(self):
        # The complete fixture includes an edit of the outer owner through a
        # private helper; editing does not remove an obligation from the stack.
        program=checked((HERE/'program.vive').read_text())
        self.assertEqual(program.functions['inspect']['parameters'][0][1],'Lease')

    def test_inference_cannot_create_implicit_owner_parameters(self):
        source = (HERE/'program.vive').read_text()
        candidates = (
            source.replace('inspect(edit owner:Lease', 'inspect(owner'),
            source + '\nextra(first,second)->Result[Value,Op]{ '
                     'a := read(first); b := read(second); return a; }\n',
        )
        for name, candidate in zip(('implicit-edit', 'two-inferred-owners'), candidates):
            with self.subTest(case=name):
                with self.assertRaises(Diagnostic) as caught:
                    checked(candidate)
                self.assertEqual(caught.exception.code, 'S_RESOURCE')
                self.assertIn('explicit', caught.exception.message)

    def test_corpus_distinguishes_zero_errors_from_absence(self):
        cases=json.loads((HERE/'cases.json').read_text())['cases']
        self.assertEqual(len(cases),42)
        all_zero=next(c for c in cases if c['id']=='ordinary-7-zero')['expected']
        self.assertEqual(all_zero['words'],[7,0,0,0])
        self.assertEqual(all_zero['finalizations'],[1,1])
        self.assertEqual(all_zero['events'][-2:],['close:inner:err:0','close:outer:err:0'])


if __name__ == '__main__': unittest.main()
