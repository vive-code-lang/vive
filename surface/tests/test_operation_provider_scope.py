"""One explicitly checked provider supplies the nested callable namespace."""
from copy import deepcopy
from functools import partial
import json
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic
from surface.compiler.operation_source import probe

ROOT=Path(__file__).resolve().parents[2]
HERE=ROOT/'surface/tests/operations/settlement/nested/source'
scoped=partial(probe,result_mode='scoped-row')

class OperationProviderScope(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus=json.loads((HERE/'scoped/cases.json').read_text())
        report=json.loads((ROOT/'docs/spec/results/surface-nested-operation-generation.json').read_text())
        cls.interface=json.loads(next(c['stdout'] for c in report['commands'] if c['label']=='baseline-provider-query'))

    def library(self,interface=None):
        interface=deepcopy(self.interface) if interface is None else interface
        close=next(p for p in interface['procedures'] if p['name']=='close_ready')
        for name in ('fixture_choice','finish'):
            choice=deepcopy(close);choice['name']=name;choice['formals']=[f for f in choice['formals'] if f['name']=='slot'];interface['procedures'].append(choice)
        settled=deepcopy(next(f for p in interface['procedures'] if p['name']=='late_ack' for f in p['formals'] if f['name']=='done'))
        settled.update(entry=True,ok=True,err=True,name='first');second={**settled,'name':'second'}
        pair=deepcopy(close);pair['name']='fixture_pair';pair['formals']=[deepcopy(close['formals'][0]),settled,second];interface['procedures'].append(pair)
        return CoreLibrary(ROOT/'core/bench/resource/owned-read/protocol.vive',interface)

    def test_six_frozen_scope_and_custody_refusals(self):
        self.assertEqual(len(self.corpus['refusals']),6)
        for case in self.corpus['refusals']:
            with self.subTest(id=case['id']),self.assertRaises(Diagnostic) as error:
                scoped(case['source'],self.library(),source_name='scoped.vive')
            self.assertEqual(error.exception.code,case['code'],case['id'])
            self.assertEqual(error.exception.token.source,'scoped.vive')

    def test_scoped_source_emits_the_same_core_as_the_frozen_qualified_row(self):
        for name in ('inferred','explicit','generation'):
            with self.subTest(name=name):
                short=scoped((HERE/'scoped'/f'{name}.vive').read_text(),self.library())
                full=probe((HERE/'row'/f'{name}.vive').read_text(),self.library(),result_mode='canonical-row')
                self.assertEqual(short.emit()[0],full.emit()[0])
                self.assertEqual(short.plan.boundary,full.plan.boundary)

    def test_explicit_qualification_repairs_the_private_entry_collision(self):
        source=next(c['source'] for c in self.corpus['refusals'] if c['id']=='private-entry-shadow')
        fixed=source.replace('{ finish()','{ core.finish()')
        unit=scoped(fixed,self.library());self.assertIn('  call finish ',unit.emit()[0])
        self.assertEqual(unit.plan.boundary.roles('ok'),('slot','first','second'))

    def test_provider_names_matching_intrinsics_require_qualification(self):
        for name in ('drop','exchange'):
            interface=deepcopy(self.interface)
            helper=deepcopy(next(p for p in interface['procedures'] if p['name']=='close_ready'))
            helper.update(name=name,formals=[helper['formals'][0]])
            interface['procedures'].append(helper)
            source=self.corpus['accepted']['short'].replace('fixture_choice()',name+'()')
            with self.subTest(name=name),self.assertRaises(Diagnostic):scoped(source,self.library(deepcopy(interface)))
            repaired=source.replace(name+'()','core.'+name+'()')
            unit=scoped(repaired,self.library(interface))
            self.assertIn('  call '+name+' ',unit.emit()[0])
            self.assertEqual(unit.plan.boundary.roles('ok'),('slot','first','second'))

    def test_unrelated_declarations_and_noncallable_locals_cannot_rebind_calls(self):
        source=self.corpus['accepted']['short']
        interface=deepcopy(self.interface);interface['procedures'].reverse()
        self.assertEqual(scoped(source,self.library()).emit()[0],scoped(source,self.library(interface)).emit()[0])
        local=source.replace('{ fixture_choice()', '{ fixture_choice := 7; drop(fixture_choice); fixture_choice()')
        qualified=local.replace('fixture_choice()','core.fixture_choice()')
        self.assertEqual(scoped(local,self.library()).emit()[0],probe(qualified,self.library(),result_mode='canonical-row').emit()[0])

    def test_missing_provider_and_other_modes_do_not_gain_implicit_search(self):
        source=self.corpus['accepted']['short']
        with self.assertRaises(Diagnostic):scoped(source,None)
        for mode in ('named','canonical-row','positional-control'):
            with self.subTest(mode=mode),self.assertRaises(Diagnostic):probe(source,self.library(),result_mode=mode)
        from surface.compiler.modules import load
        with self.assertRaises(Diagnostic) as caught:load(HERE/'scoped/generation.vive')
        self.assertEqual(caught.exception.code,'S_LIBRARY')
        checked=load(HERE/'scoped/generation.vive',self.library())
        self.assertEqual(checked.operation_contract('finish')['admission'],
                         'private-nested-operation-continuation')

    def test_source_maps_preserve_authored_bare_and_qualified_call_locations(self):
        source=(HERE/'scoped/generation.vive').read_text()
        unit=scoped(source,self.library(),source_name='scoped.vive');text,locations=unit.emit()
        by_line={r['core_line']:r for r in locations};authored=source.splitlines()
        for number,line in enumerate(text.splitlines(),1):
            if not line.strip().startswith('call '):continue
            target=line.strip().split()[1];location=by_line[number]
            fragment=authored[location['line']-1][location['column']-1:]
            self.assertEqual(location['source'],'scoped.vive')
            self.assertTrue(fragment.startswith(('core.'+target,target+'(')),(target,fragment))

if __name__=='__main__':unittest.main()
