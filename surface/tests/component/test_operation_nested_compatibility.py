"""Frozen flat contracts must survive nesting, hidden words and buffer exchange."""
from copy import deepcopy
import json
from pathlib import Path
import unittest


from surface.tests.native import Diagnostic
from surface.tests.fixtures.operations import Unit
from surface.tests.fixtures.operations import NestedOperations


class OperationNestedCompatibility(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fixture = NestedOperations()

    def test_five_old_flat_sources_retain_complete_boundary_and_literals(self):
        for case in self.fixture.legacy['positive']:
            with self.subTest(case=case['id']):
                path=Path(__file__).resolve().parents[3]/'docs/spec/results/surface-operation-continuation-probe.json'
                frozen=next(row['contract'] for row in json.loads(path.read_text())['body_sources']['positive'] if row['id']==case['id'])
                current=self.fixture.unit(case['source']).contract()
                for key in ('roles','ordinary_exits','bound_literals','identity_forwarded_exits'):
                    self.assertEqual(current[key],frozen[key])
                self.assertNotIn('value',{f['name'] for f in current['roles']})

    def test_nested_source_keeps_exact_roles_and_authored_exchange_origin(self):
        unit=self.fixture.unit()
        for edge,roles in self.fixture.corpus['expected'].items():
            self.assertEqual(list(unit.roles(edge)),roles)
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
            # The public parser handles raw word and exchange-policy syntax before tree elaboration.
            public_code={'S_TREE_WORD':'S_BODY_WORD','S_TREE_POLICY':'S_BODY_POLICY'}.get(case['code'],case['code'])
            self.assertEqual(caught.exception.code,public_code)
            self.assertEqual(caught.exception.token.source,'client.vive')

    def test_fresh_word_exit_masks_cannot_reuse_prior_literal_admission(self):
        first=self.fixture.unit()
        changed=deepcopy(self.fixture.interface)
        target=next(p for p in changed['procedures'] if p['name']=='target_first')
        next(f for f in target['formals'] if f['name']=='value')['err']=False
        with self.assertRaises(Diagnostic) as caught:self.fixture.unit(metadata=changed)
        self.assertEqual(caught.exception.code,'S_TREE_BIND')
        second=self.fixture.unit()
        self.assertEqual(first.emit(),second.emit())
        self.assertEqual(first.contract()['bound_literals'],second.contract()['bound_literals'])

    def test_hidden_literals_remain_inside_the_complete_frame_budget(self):
        def source(count):
            names=['n'+str(i) for i in range(count)]
            return ('module completion; finish = core.target_first(value:0) { '+
                    ' '.join(n+' := 0;' for n in names)+' drop(data); return ('+','.join(names+['late'])+'); }')
        unit=self.fixture.unit(source(250))
        self.assertEqual(len(unit.roles('ok')),252)
        with self.assertRaises(Diagnostic) as caught:self.fixture.unit(source(251))
        self.assertEqual(caught.exception.code,'S_LIMIT')


if __name__=='__main__':unittest.main()
