"""Independent owner-call shapes; metadata never substitutes for Core admission."""
from pathlib import Path
import unittest
from surface.tests.native import Diagnostic, Provider, check

LIBRARY=Path(__file__).parents[1]/'resources/owned/library.vive'

def interface():
    def formal(name,ty,bits):
        return dict(name=name,ty=ty,loanFrom=None,**dict(zip(('entry','ok','err'),bits)))
    return dict(nominals=[dict(name='H',params=[],resource=False,hostOwned=False,constructible=False,fields=[])],
        procedures=[dict(name='finish',params=[],keyParams=[],orderParams=[],formals=[
            formal('h',{'kind':'nominal','name':'H','arguments':[]},(True,False,False)),
            formal('error',{'kind':'word'},(False,False,True))])])

def bind(data, parameters=('take h:H',), result='Result[Done,Code]'):
    source = f"""module bindings;
domain Code=0..63;
domain Done=0..0;
resource H using discard;
discard(take h:H)->Result[Done,Code];
finish({','.join(parameters)})->{result};
pub run()->Done{{return 0;}}
"""
    # A distinct stable finalizer keeps the physical finish frame under test
    # independent from the one-argument trap cleanup declaration.
    drop = {**interface()['procedures'][0], 'name': 'discard'}
    declarations = {**data, 'procedures': [*data['procedures'], drop]}
    program = check(source, Provider(LIBRARY, declarations))
    return program.observation['providers']['finish']


class OwnerBindings(unittest.TestCase):
    def test_word_copy_extension_cannot_widen_owner_input_admission(self):
        for ok,err in ((False,True),(True,False),(False,False)):
            data=interface()
            data['procedures'][0]['formals'].append(dict(name='mode',ty={'kind':'word'},
                loanFrom=None,entry=True,ok=ok,err=err))
            with self.subTest(ok=ok,err=err),self.assertRaises(Diagnostic):
                bind(data, ('take h:H', 'mode:Code'))

    def test_singleton_success_and_ordinary_wrapper(self):
        p=bind(interface())
        self.assertEqual((p['callee'], p['inputs']), ('finish', [0]))
        self.assertEqual((p['ok'], p['err']), ({'outputs': [], 'singleton': 0}, {'outputs': [1], 'singleton': None}))
        self.assertEqual([(f['name'], f['type'], f['entry'], f['ok'], f['err']) for f in p['formals']],
                         [('h', 'H', True, False, False), ('error', 'word', False, False, True)])

    def test_surviving_take_needs_a_field_on_that_exit(self):
        for tag in ('Ok', 'Err'):
            data = interface()
            formals = data['procedures'][0]['formals']
            formals[0][tag.lower()] = True
            args = ('take ticket:H',)
            with self.subTest(tag=tag):
                with self.assertRaisesRegex(Diagnostic, f"{tag} .*taken input 'h'"):
                    bind(data, args)
                if tag == 'Err':
                    # Return the handle in place of the error word.
                    formals.pop()
                result = 'Result[H,Code]' if tag == 'Ok' else 'Result[Done,H]'
                plan = bind(data, args, result)
                self.assertEqual(plan[tag.lower()]['outputs'], plan['inputs'])

    def test_retained_edit_cannot_supply_a_fresh_owner(self):
        data = interface()
        data['procedures'][0]['formals'][0].update(ok=True, err=True)
        with self.assertRaisesRegex(Diagnostic, "Ok needs an owner.*H"):
            bind(data, ('edit ticket:H',), 'Result[H,Code]')

    def test_wrong_nominal_or_loan_cannot_bind(self):
        for field,value in [('ty',{'kind':'nominal','name':'Other','arguments':[]}),('loanFrom','error'),('loanFromAny',['a','b']),('pairedFrom',['a','b'])]:
            data=interface();data['procedures'][0]['formals'][0][field]=value
            with self.subTest(field=field),self.assertRaises(Diagnostic):bind(data)

    def test_representation_host_and_generic_contracts_refuse(self):
        for field,value in [('constructible',True),('hostOwned',True),('params',['T']),
                            ('anchor',{'kind':'word'}),('pairedRoots',[{'kind':'word'},{'kind':'word'}])]:
            data=interface();data['nominals'][0][field]=value
            with self.subTest(field=field),self.assertRaises(Diagnostic):bind(data)

    def test_scalar_formal_cannot_hide_dependency_metadata(self):
        for field in ('loanFromAny','pairedFrom'):
            data=interface(); data['procedures'][0]['formals'][1][field]=['a','b']
            with self.subTest(field=field),self.assertRaises(Diagnostic):bind(data)

    def test_unmatched_input_and_extra_owner_refuse(self):
        with self.assertRaises(Diagnostic):
            bind(interface(), ('other:Code',))
        data=interface();extra={**data['procedures'][0]['formals'][0],'name':'second'}
        data['procedures'][0]['formals'].append(extra)
        with self.assertRaises(Diagnostic):bind(data)

    def test_unique_owner_mapping_keeps_scalar_names_and_physical_order(self):
        data=interface()
        scalar=lambda name:dict(name=name,ty={'kind':'word'},entry=True,ok=True,err=True,loanFrom=None)
        data['procedures'][0]['formals']=[scalar('right'),*data['procedures'][0]['formals'],scalar('left')]
        plan = bind(data, ('left:Code', 'take ticket:H', 'right:Code'))
        self.assertEqual(plan['inputs'], [3, 1, 0])
        self.assertEqual([f['name'] for f in plan['formals']], ['right', 'h', 'error', 'left'])
        for parameters in (('renamed:Code', 'take ticket:H', 'right:Code'),
                           ('left:Code', 'take ticket:H'),
                           ('left:Code', 'take ticket:H', 'take second:H', 'right:Code')):
            with self.subTest(parameters=parameters), self.assertRaises(Diagnostic):
                bind(data, parameters)

if __name__=='__main__':unittest.main()
