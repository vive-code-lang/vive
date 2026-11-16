"""Owner transitions must preserve both exit masks and private nominal custody."""
from copy import deepcopy
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, Provider, check

LIBRARY=Path(__file__).parents[1]/'transitions/outcomes/library.vive'

def interface():
    def formal(name,kind,bits):
        ty={'kind':'word'} if kind=='word' else {'kind':'nominal','name':kind,'arguments':[]}
        return dict(name=name,ty=ty,loanFrom=None,**dict(zip(('entry','ok','err'),bits)))
    return dict(nominals=[dict(name=n,params=[],resource=True,hostOwned=False,constructible=False,fields=[])
        for n in ('Live','Held')],procedures=[dict(name='close',params=[],keyParams=[],orderParams=[],formals=[
            formal('before','Live',(True,False,False)),formal('mode','word',(True,True,True)),
            formal('after','Held',(False,True,True)),formal('why','word',(False,False,True))])])

def bind(data, mode='take', params=('ticket', 'mode'), error_owner='Held',
         success_scalar=None, error_scalar='Code'):
    data = deepcopy(data)
    owners = ['Live', 'Held'] + (['Other'] if error_owner == 'Other' else [])
    finalizers = []
    for owner in owners:
        name = 'finish_' + owner
        formal = dict(name='ticket', ty={'kind': 'nominal', 'name': owner, 'arguments': []},
                      entry=True, ok=False, err=False)
        data['procedures'].append(dict(name=name, params=[], keyParams=[], orderParams=[], formals=[formal]))
        finalizers.append(f'resource {owner} using {name};\n{name}(take ticket:{owner})->Result[Done,Done];')
    if 'Other' in owners:
        data['nominals'].append(dict(name='Other', params=[], resource=True, hostOwned=False,
                                     constructible=False, fields=[]))
    resources = '\n'.join(finalizers)
    parameters = ','.join(f'{mode} ticket:Live' if p == 'ticket' else f'{p}:Code' for p in params)
    ok = ','.join(filter(None, ('Held', success_scalar)))
    err = ','.join(filter(None, (error_owner, error_scalar)))
    source = f"""module transitions;
domain Code=0..31;
domain Seven=7..7;
domain Done=0..0;
{resources}
sum Closed {{ Ok({ok}), Err({err}) }}
close({parameters})->Closed;
pub run()->Bool {{ return true; }}
"""
    return check(source, Provider.for_source(LIBRARY, data),
                 source_profile='readonly-bytes').observation['providers']['close']

class TransitionBindings(unittest.TestCase):
    def test_word_copy_extension_cannot_widen_transition_input_admission(self):
        for ok,err in ((False,True),(True,False),(False,False)):
            data=interface();data['procedures'][0]['formals'][1].update(ok=ok,err=err)
            with self.subTest(ok=ok,err=err),self.assertRaises((Diagnostic, RuntimeError)):
                bind(data)

    def test_exact_roles_and_source_order(self):
        plan=bind(interface())
        self.assertEqual([(f['name'], f['ty']['name']) for f in plan['formals'] if f['ty']['kind'] == 'nominal'],
                         [('before', 'Live'), ('after', 'Held')])
        self.assertEqual(plan['inputs'], [0, 1])
        self.assertEqual(plan['ok']['outputs'], [2])
        self.assertEqual(plan['err']['outputs'], [2, 3])
        self.assertEqual(bind(interface(),params=('mode','ticket'))['inputs'], [1, 0])

    def test_old_owner_must_be_consumed_and_new_owner_present_on_both_exits(self):
        for index,exit,value in ((0,'ok',True),(0,'err',True),(2,'ok',False),(2,'err',False)):
            data=interface();data['procedures'][0]['formals'][index][exit]=value
            with self.subTest(index=index,exit=exit),self.assertRaises((Diagnostic, RuntimeError)):bind(data)
        with self.assertRaises((Diagnostic, RuntimeError)):bind(interface(),mode='edit')

    def test_each_nominal_must_stay_opaque_ordinary_and_unanchored(self):
        for index in (0,1):
            for field,value in (('hostOwned',True),('constructible',True),('params',['T']),('anchor',{'kind':'word'}),('pairedRoots',[{'kind':'word'},{'kind':'word'}])):
                data=interface();data['nominals'][index][field]=value
                with self.subTest(index=index,field=field),self.assertRaises((Diagnostic, RuntimeError)):bind(data)

    def test_loans_and_additional_or_wrong_owner_slots_reject(self):
        for index in (0,2):
            for field,value in (('loanFrom','mode'),('loanFromAny',['a','b']),('pairedFrom',['a','b']),('ty',{'kind':'nominal','name':'Other','arguments':[]})):
                data=interface();data['procedures'][0]['formals'][index][field]=value
                with self.subTest(index=index,field=field),self.assertRaises((Diagnostic, RuntimeError)):bind(data)
        data=interface();extra=deepcopy(data['procedures'][0]['formals'][2]);extra['name']='second'
        data['procedures'][0]['formals'].append(extra)
        with self.assertRaises((Diagnostic, RuntimeError)):bind(data)

    def test_scalar_cause_cannot_disappear_or_be_guessed(self):
        with self.assertRaises((Diagnostic, RuntimeError)):bind(interface(),error_scalar=None)
        data=interface();data['procedures'][0]['formals'].pop()
        with self.assertRaises((Diagnostic, RuntimeError)):bind(data)
        # An explicitly singleton cause may be reconstructed if no word exists.
        self.assertEqual(bind(data,error_scalar='Seven')['err']['singleton'],7)
        for params in (('ticket','other'),('ticket','ticket','mode'),('mode',)):
            with self.subTest(params=params),self.assertRaises((Diagnostic, RuntimeError)):bind(interface(),params=params)

    def test_retained_refusal_maps_to_input_not_vacant_output(self):
        data=interface();formals=data['procedures'][0]['formals']
        formals[0]['err']=True;formals[2]['err']=False
        plan=bind(data,error_owner='Live')
        self.assertEqual(plan['ok']['outputs'], [2])
        self.assertEqual(plan['err']['outputs'], [0, 3])
        # The error arm cannot claim the absent new owner, or a third nominal.
        for error_nominal in ('Held','Other'):
            with self.subTest(error_nominal=error_nominal),self.assertRaises((Diagnostic, RuntimeError)):
                bind(data,error_owner=error_nominal)

    def test_retained_refusal_requires_transfer_and_exactly_one_owner_per_exit(self):
        for change in ('edit','both-live','neither-live','retained-success'):
            data=interface();formals=data['procedures'][0]['formals']
            formals[0]['err']=True;formals[2]['err']=False
            if change=='both-live':formals[2]['err']=True
            if change=='neither-live':formals[0]['err']=False
            if change=='retained-success':formals[0]['ok']=True
            with self.subTest(change=change),self.assertRaises((Diagnostic, RuntimeError)):
                bind(data,mode='edit' if change=='edit' else 'take',error_owner='Live')

if __name__=='__main__':unittest.main()
