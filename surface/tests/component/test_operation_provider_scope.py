"""One explicitly checked provider supplies the nested callable namespace."""
from copy import deepcopy
from functools import partial
import unittest

from surface.compiler.frontend import Diagnostic
from surface.compiler.operation_source import probe

from surface.tests.fixtures.operations import ScopedOperations, SOURCE as HERE
scoped=partial(probe,result_mode='scoped-row')

class OperationProviderScope(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fixture = ScopedOperations()

    def test_scope_and_custody_refusals(self):
        for case in self.fixture.corpus['refusals']:
            with self.subTest(id=case['id']),self.assertRaises(Diagnostic) as error:
                scoped(case['source'],self.fixture.library(),source_name='scoped.vive')
            self.assertEqual(error.exception.code,case['code'],case['id'])
            self.assertEqual(error.exception.token.source,'scoped.vive')

    def test_scoped_source_emits_the_same_core_as_the_frozen_qualified_row(self):
        for name in ('inferred','explicit','generation'):
            with self.subTest(name=name):
                short=scoped((HERE/'scoped'/f'{name}.vive').read_text(),self.fixture.library())
                full=probe((HERE/'row'/f'{name}.vive').read_text(),self.fixture.library(),result_mode='canonical-row')
                self.assertEqual(short.emit()[0],full.emit()[0])
                self.assertEqual(short.plan.boundary,full.plan.boundary)

    def test_explicit_qualification_repairs_the_private_entry_collision(self):
        source=next(c['source'] for c in self.fixture.corpus['refusals'] if c['id']=='private-entry-shadow')
        fixed=source.replace('{ finish()','{ core.finish()')
        unit=scoped(fixed,self.fixture.library());self.assertIn('  call finish ',unit.emit()[0])
        self.assertEqual(unit.plan.boundary.roles('ok'),('slot','first','second'))

    def test_provider_names_matching_intrinsics_require_qualification(self):
        for name in ('drop','exchange'):
            interface=deepcopy(self.fixture.interface)
            helper=deepcopy(next(p for p in interface['procedures'] if p['name']=='close_ready'))
            helper.update(name=name,formals=[helper['formals'][0]])
            interface['procedures'].append(helper)
            source=self.fixture.corpus['accepted']['short'].replace('fixture_choice()',name+'()')
            with self.subTest(name=name),self.assertRaises(Diagnostic):scoped(source,self.fixture.library(deepcopy(interface)))
            repaired=source.replace(name+'()','core.'+name+'()')
            unit=scoped(repaired,self.fixture.library(interface))
            self.assertIn('  call '+name+' ',unit.emit()[0])
            self.assertEqual(unit.plan.boundary.roles('ok'),('slot','first','second'))

    def test_unrelated_declarations_and_noncallable_locals_cannot_rebind_calls(self):
        source=self.fixture.corpus['accepted']['short']
        interface=deepcopy(self.fixture.interface);interface['procedures'].reverse()
        self.assertEqual(scoped(source,self.fixture.library()).emit()[0],scoped(source,self.fixture.library(interface)).emit()[0])
        local=source.replace('{ fixture_choice()', '{ fixture_choice := 7; drop(fixture_choice); fixture_choice()')
        qualified=local.replace('fixture_choice()','core.fixture_choice()')
        self.assertEqual(scoped(local,self.fixture.library()).emit()[0],probe(qualified,self.fixture.library(),result_mode='canonical-row').emit()[0])

    def test_missing_provider_and_other_modes_do_not_gain_implicit_search(self):
        source=self.fixture.corpus['accepted']['short']
        with self.assertRaises(Diagnostic):scoped(source,None)
        for mode in ('named','canonical-row','positional-control'):
            with self.subTest(mode=mode),self.assertRaises(Diagnostic):probe(source,self.fixture.library(),result_mode=mode)
        from surface.compiler.modules import load
        with self.assertRaises(Diagnostic) as caught:load(HERE/'scoped/generation.vive')
        self.assertEqual(caught.exception.code,'S_LIBRARY')
        checked=load(HERE/'scoped/generation.vive',self.fixture.library())
        self.assertEqual(checked.operation_contract('finish')['admission'],
                         'private-nested-operation-continuation')

    def test_source_maps_preserve_authored_bare_and_qualified_call_locations(self):
        source=(HERE/'scoped/generation.vive').read_text()
        unit=scoped(source,self.fixture.library(),source_name='scoped.vive');text,locations=unit.emit()
        by_line={r['core_line']:r for r in locations};authored=source.splitlines()
        for number,line in enumerate(text.splitlines(),1):
            if not line.strip().startswith('call '):continue
            target=line.strip().split()[1];location=by_line[number]
            fragment=authored[location['line']-1][location['column']-1:]
            self.assertEqual(location['source'],'scoped.vive')
            self.assertTrue(fragment.startswith(('core.'+target,target+'(')),(target,fragment))

if __name__=='__main__':unittest.main()
