"""Frozen flat contracts must survive nesting, hidden words and buffer exchange."""
from copy import deepcopy
import unittest

from surface.compiler.frontend import Diagnostic
from surface.compiler.operation_bodies import probe as flat
from surface.compiler.operation_source import elaborate, parse, probe

from surface.tests.fixtures.operations import NestedOperations


class OperationNestedCompatibility(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fixture = NestedOperations()

    def test_five_old_flat_sources_retain_complete_boundary_and_literals(self):
        for case in self.fixture.legacy['positive']:
            with self.subTest(case=case['id']):
                control=flat(case['source'],self.fixture.library(),syntax='continuation')
                current=self.fixture.unit(case['source'])
                self.assertEqual(current.plan.boundary,control.plan.boundary)
                self.assertEqual(current.plan.literals,control.plan.specialized.literals)
                self.assertEqual(current.identity_edges,control.identity_edges)
                self.assertNotIn('value',{f.name for f in current.plan.boundary.formals})

    def test_nested_source_keeps_exact_roles_and_authored_exchange_origin(self):
        unit=self.fixture.unit()
        for edge,roles in self.fixture.corpus['expected'].items():
            self.assertEqual(list(unit.plan.boundary.roles(edge)),roles)
        text,mappings=unit.emit();lines=text.splitlines()
        row=next(r for r in mappings if lines[r['core_line']-1].startswith('  buffer.exchange'))
        self.assertEqual((row['line'],row['source']),(5,'client.vive'))
        self.assertEqual([r['core_line'] for r in mappings],
                         [i for i, line in enumerate(lines, 1) if line.strip() and not line.startswith('import ')])

    def test_source_neighbors_reject_without_hiding_duties(self):
        for case in self.fixture.corpus['refusals']:
            self.assertEqual(self.fixture.source.count(case['old']),1)
            with self.subTest(case=case['id']),self.assertRaises(Diagnostic) as caught:
                self.fixture.unit(self.fixture.source.replace(case['old'],case['new']))
            self.assertEqual(caught.exception.code,case['code'])
            self.assertEqual(caught.exception.token.source,'client.vive')

    def test_fresh_word_exit_masks_cannot_reuse_prior_literal_admission(self):
        parsed=parse(self.fixture.source,result_mode='scoped-row');before=deepcopy(parsed)
        first=elaborate(parsed,self.fixture.library())
        changed=deepcopy(self.fixture.interface)
        target=next(p for p in changed['procedures'] if p['name']=='target_first')
        next(f for f in target['formals'] if f['name']=='value')['err']=False
        with self.assertRaises(Diagnostic) as caught:elaborate(parsed,self.fixture.library(changed))
        self.assertIn('retained on both exits',caught.exception.message)
        self.assertEqual(parsed,before)
        second=elaborate(parsed,self.fixture.library())
        self.assertEqual(first.emit(),second.emit())
        self.assertIsNot(first.plan.slots[0],second.plan.slots[0])

    def test_hidden_literals_remain_inside_the_complete_frame_budget(self):
        def source(count):
            names=['n'+str(i) for i in range(count)]
            return ('module completion; finish = core.target_first(value:0) { '+
                    ' '.join(n+' := 0;' for n in names)+' drop(data); return ('+','.join(names+['late'])+'); }')
        unit=self.fixture.unit(source(250))
        self.assertEqual(len(unit.plan.slots),256)
        with self.assertRaises(Diagnostic) as caught:self.fixture.unit(source(251))
        self.assertIn('256 frame slots',caught.exception.message)


if __name__=='__main__':unittest.main()
