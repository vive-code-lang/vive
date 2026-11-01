"""Independent owner-call shapes; metadata never substitutes for Core admission."""
from pathlib import Path
import sys
import unittest
sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from compiler.core_calls import CoreLibrary

LIBRARY=Path(__file__).parents[1]/'resources/owned/library.vive'

def interface():
    def formal(name,ty,bits):
        return dict(name=name,ty=ty,loanFrom=None,**dict(zip(('entry','ok','err'),bits)))
    return dict(nominals=[dict(name='H',params=[],resource=False,hostOwned=False,constructible=False)],
        procedures=[dict(name='finish',params=[],keyParams=[],orderParams=[],formals=[
            formal('h',{'kind':'nominal','name':'H','arguments':[]},(True,False,False)),
            formal('error',{'kind':'word'},(False,False,True))])])

def bind(data):
    return CoreLibrary(LIBRARY,data).bind_owner('finish',['h'],'H','take','h',(0,None))

class OwnerBindings(unittest.TestCase):
    def test_word_copy_extension_cannot_widen_owner_input_admission(self):
        for ok,err in ((False,True),(True,False),(False,False)):
            data=interface()
            data['procedures'][0]['formals'].append(dict(name='mode',ty={'kind':'word'},
                loanFrom=None,entry=True,ok=ok,err=err))
            with self.subTest(ok=ok,err=err),self.assertRaisesRegex(ValueError,'input word must remain present'):
                CoreLibrary(LIBRARY,data).bind_owner('finish',['h','mode'],'H','take','h',(0,None))

    def test_singleton_success_and_ordinary_wrapper(self):
        p=bind(interface())
        self.assertEqual((p.mode,p.nominal,p.owner,p.constants),('take','H','h',(0,None)))
        self.assertEqual(p.occupancy,((True,False,False),(False,False,True)))

    def test_both_exits_must_consume(self):
        for exit in ('ok','err'):
            data=interface();data['procedures'][0]['formals'][0][exit]=True
            with self.subTest(exit=exit),self.assertRaises(ValueError):bind(data)

    def test_wrong_nominal_or_loan_cannot_bind(self):
        for field,value in [('ty',{'kind':'nominal','name':'Other','arguments':[]}),('loanFrom','error'),('loanFromAny',['a','b']),('pairedFrom',['a','b'])]:
            data=interface();data['procedures'][0]['formals'][0][field]=value
            with self.subTest(field=field),self.assertRaises(ValueError):bind(data)

    def test_representation_host_and_generic_contracts_refuse(self):
        for field,value in [('constructible',True),('hostOwned',True),('params',['T']),
                            ('anchor',{'kind':'word'}),('pairedRoots',[{'kind':'word'},{'kind':'word'}])]:
            data=interface();data['nominals'][0][field]=value
            with self.subTest(field=field),self.assertRaises(ValueError):bind(data)

    def test_scalar_formal_cannot_hide_dependency_metadata(self):
        for field in ('loanFromAny','pairedFrom'):
            data=interface(); data['procedures'][0]['formals'][1][field]=['a','b']
            with self.subTest(field=field),self.assertRaises(ValueError):bind(data)

    def test_unmatched_input_and_extra_owner_refuse(self):
        with self.assertRaises(ValueError):
            CoreLibrary(LIBRARY,interface()).bind_owner('finish',['other'],'H','take','absent',(0,None))
        data=interface();extra={**data['procedures'][0]['formals'][0],'name':'second'}
        data['procedures'][0]['formals'].append(extra)
        with self.assertRaises(ValueError):bind(data)

    def test_unique_owner_mapping_keeps_scalar_names_and_physical_order(self):
        data=interface()
        scalar=lambda name:dict(name=name,ty={'kind':'word'},entry=True,ok=True,err=True,loanFrom=None)
        data['procedures'][0]['formals']=[scalar('right'),*data['procedures'][0]['formals'],scalar('left')]
        library=CoreLibrary(LIBRARY,data)
        plan=library.bind_owner('finish',['left','ticket','right'],'H','take','ticket',(0,None))
        self.assertEqual(plan.inputs,('left','h','right'))
        self.assertEqual(plan.formals,('right','h','error','left'))
        for inputs in (['renamed','ticket','right'],['left','ticket'],['left','ticket','ticket','right']):
            with self.subTest(inputs=inputs),self.assertRaises(ValueError):
                library.bind_owner('finish',inputs,'H','take','ticket',(0,None))

if __name__=='__main__':unittest.main()
