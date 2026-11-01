"""Owner transitions must preserve both exit masks and private nominal custody."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from compiler.core_calls import CoreLibrary

LIBRARY=Path(__file__).parents[1]/'transitions/outcomes/library.vive'

def interface():
    def formal(name,kind,bits):
        ty={'kind':'word'} if kind=='word' else {'kind':'nominal','name':kind,'arguments':[]}
        return dict(name=name,ty=ty,loanFrom=None,**dict(zip(('entry','ok','err'),bits)))
    return dict(nominals=[dict(name=n,params=[],resource=True,hostOwned=False,constructible=False,fields=[])
        for n in ('Live','Held')],procedures=[dict(name='close',params=[],keyParams=[],orderParams=[],formals=[
            formal('before','Live',(True,False,False)),formal('mode','word',(True,True,True)),
            formal('after','Held',(False,True,True)),formal('why','word',(False,False,True))])])

def bind(data,mode='take',params=('ticket','mode'),scalar_kinds=(None,'Code'),singletons=(0,None)):
    return CoreLibrary(LIBRARY,data).bind_transition('close',params,'Live',mode,'ticket','Held',scalar_kinds,singletons)

class TransitionBindings(unittest.TestCase):
    def test_word_copy_extension_cannot_widen_transition_input_admission(self):
        for ok,err in ((False,True),(True,False),(False,False)):
            data=interface();data['procedures'][0]['formals'][1].update(ok=ok,err=err)
            with self.subTest(ok=ok,err=err),self.assertRaisesRegex(ValueError,'input word must remain present'):
                bind(data)

    def test_exact_roles_and_source_order(self):
        plan=bind(interface())
        self.assertEqual((plan.owner,plan.output_owner,plan.nominal,plan.output_nominal),('before','after','Live','Held'))
        self.assertEqual(plan.inputs,('before','mode'))
        self.assertEqual(plan.mode,'transition')
        self.assertEqual(bind(interface(),params=('mode','ticket')).inputs,('mode','before'))

    def test_old_owner_must_be_consumed_and_new_owner_present_on_both_exits(self):
        for index,exit,value in ((0,'ok',True),(0,'err',True),(2,'ok',False),(2,'err',False)):
            data=interface();data['procedures'][0]['formals'][index][exit]=value
            with self.subTest(index=index,exit=exit),self.assertRaises(ValueError):bind(data)
        with self.assertRaises(ValueError):bind(interface(),mode='edit')

    def test_each_nominal_must_stay_opaque_ordinary_and_unanchored(self):
        for index in (0,1):
            for field,value in (('hostOwned',True),('constructible',True),('params',['T']),('anchor',{'kind':'word'}),('pairedRoots',[{'kind':'word'},{'kind':'word'}])):
                data=interface();data['nominals'][index][field]=value
                with self.subTest(index=index,field=field),self.assertRaises(ValueError):bind(data)

    def test_loans_and_additional_or_wrong_owner_slots_reject(self):
        for index in (0,2):
            for field,value in (('loanFrom','mode'),('loanFromAny',['a','b']),('pairedFrom',['a','b']),('ty',{'kind':'nominal','name':'Other','arguments':[]})):
                data=interface();data['procedures'][0]['formals'][index][field]=value
                with self.subTest(index=index,field=field),self.assertRaises(ValueError):bind(data)
        data=interface();extra=deepcopy(data['procedures'][0]['formals'][2]);extra['name']='second'
        data['procedures'][0]['formals'].append(extra)
        with self.assertRaises(ValueError):bind(data)

    def test_scalar_cause_cannot_disappear_or_be_guessed(self):
        with self.assertRaises(ValueError):bind(interface(),scalar_kinds=(None,None),singletons=(0,0))
        data=interface();data['procedures'][0]['formals'].pop()
        with self.assertRaises(ValueError):bind(data)
        # An explicitly singleton cause may be reconstructed if no word exists.
        self.assertEqual(bind(data,singletons=(0,7)).constants,(0,7))
        for params in (('ticket','other'),('ticket','ticket','mode'),('mode',)):
            with self.subTest(params=params),self.assertRaises(ValueError):bind(interface(),params=params)

    def test_retained_refusal_maps_to_input_not_vacant_output(self):
        data=interface();formals=data['procedures'][0]['formals']
        formals[0]['err']=True;formals[2]['err']=False
        plan=CoreLibrary(LIBRARY,data).bind_transition('close',('ticket','mode'),
            'Live','take','ticket','Held',(None,'Code'),(0,None),'Live')
        self.assertTrue(plan.retained_error)
        self.assertEqual((plan.owner,plan.output_owner),('before','after'))
        # The error arm cannot claim the absent new owner, or a third nominal.
        for error_nominal in ('Held','Other'):
            with self.subTest(error_nominal=error_nominal),self.assertRaises(ValueError):
                CoreLibrary(LIBRARY,data).bind_transition('close',('ticket','mode'),
                    'Live','take','ticket','Held',(None,'Code'),(0,None),error_nominal)

    def test_retained_refusal_requires_transfer_and_exactly_one_owner_per_exit(self):
        for change in ('edit','both-live','neither-live','retained-success'):
            data=interface();formals=data['procedures'][0]['formals']
            formals[0]['err']=True;formals[2]['err']=False
            if change=='both-live':formals[2]['err']=True
            if change=='neither-live':formals[0]['err']=False
            if change=='retained-success':formals[0]['ok']=True
            with self.subTest(change=change),self.assertRaises(ValueError):
                CoreLibrary(LIBRARY,data).bind_transition('close',('ticket','mode'),
                    'Live','edit' if change=='edit' else 'take','ticket','Held',(None,'Code'),(0,None),'Live')

if __name__=='__main__':unittest.main()
