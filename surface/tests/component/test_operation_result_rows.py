"""Canonical result rows are checked against frozen explicit-header controls."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, Provider, load, parse
from surface.tests.fixtures.operations import Unit, emit_unit, operation_contract



ROOT=Path(__file__).resolve().parents[3]
HERE=ROOT/'surface/tests/operations/settlement/nested/source'
row=Unit

class OperationResultRows(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.corpus=json.loads((HERE/'row/cases.json').read_text())
        report=json.loads((ROOT/'docs/spec/results/surface-nested-operation-generation.json').read_text())
        cls.interface=json.loads(next(c['stdout'] for c in report['commands'] if c['label']=='baseline-provider-query'))

    def library(self,interface=None):
        interface=deepcopy(self.interface) if interface is None else interface
        choice=deepcopy(next(p for p in interface['procedures'] if p['name']=='close_ready'))
        choice['name']='fixture_choice';choice['formals']=[f for f in choice['formals'] if f['name']=='slot']
        interface['procedures'].append(choice)
        return Provider(ROOT/'core/bench/resource/owned-read/protocol.vive',interface)

    def test_sixteen_frozen_refusals(self):
        self.assertEqual(len(self.corpus['refusals']),16)
        for case in self.corpus['refusals']:
            with self.subTest(case=case['id']),self.assertRaises(Diagnostic) as error:
                row(case['source'],self.library(),source_name='row.vive')
            public={'literal-without-label':'S_SYNTAX','explicit-header':'S_SYNTAX','too-large':'S_BODY_WORD'}
            self.assertEqual(error.exception.code,public.get(case['id'],case['code']),case['id'])
            self.assertEqual(error.exception.token.source,'row.vive')

    def test_fixed_row_matches_independently_written_header_and_permutation(self):
        texts=[]
        for source in (self.corpus['source'],self.corpus['permuted']):
            unit=row(source,self.library())
            self.assertEqual(unit.contract()['result_fields'],self.corpus['canonical_order'])
            self.assertEqual(list(unit.roles('ok')),['slot',*self.corpus['canonical_order']])
            texts.append(unit.emit()[0])
        for core in texts:
            self.assertIn('ok a0 a2 a3 err a0',core)
            self.assertIn('  set a2 1\n',core)
            self.assertIn('  set a3 2\n',core)
        with self.assertRaises(Diagnostic):
            row(self.corpus['header_control'],self.library())

    def test_crossing_rename_is_a_changed_interface_not_alpha_renaming(self):
        original=row(self.corpus['source'],self.library())
        renamed=row(self.corpus['crossing_rename'],self.library())
        self.assertEqual(renamed.contract()['result_fields'],self.corpus['crossing_order'])
        self.assertNotEqual(original.contract()['roles'],renamed.contract()['roles'])
        # Authored assignment remains first value -> renamed zeta, second -> second.
        # Independent native expectation for this change is [2,1], not [1,2].

    def test_distinct_values_in_both_nested_outcomes_share_one_row(self):
        source=self.corpus['distinct_branches']['source']
        core=row(source,self.library()).emit()[0]
        for value in (7,11,13,19): self.assertRegex(core, rf'  set a[0-9]+ {value}\n')
        for old,new in [('first:7, second:11','second:11, first:7'),('first:13, second:19','second:19, first:13')]:
            self.assertEqual(row(source.replace(old,new),self.library()).contract()['roles'],row(source,self.library()).contract()['roles'])

    def test_provider_discovery_and_unrelated_names_cannot_capture_row(self):
        source=(HERE/'row/generation.vive').read_text()
        expected=row(source,self.library())
        interface=deepcopy(self.interface)
        unrelated=deepcopy(next(p for p in interface['procedures'] if p['name']=='close_ready'))
        unrelated['name']='unrelated';next(f for f in unrelated['formals'] if f['name']=='ready')['name']='revision'
        interface['procedures'].append(unrelated);interface['procedures'].reverse()
        for proc in interface['procedures']:proc['formals'].reverse()
        changed=row(source,self.library(interface))
        self.assertEqual(changed.contract()['result_fields'],['reused','revision'])
        self.assertEqual(changed.roles('ok'),expected.roles('ok'))

    def test_legacy_membership_and_public_named_rows_keep_their_contracts(self):
        legacy=(HERE/'legacy-return.vive').read_text()
        self.assertEqual(row(legacy,self.library()).roles('ok'),('slot','first','second'))
        self.assertNotIn('result_fields',row(legacy,self.library()).contract())
        for name in ('inferred','explicit','generation'):
            with self.subTest(name=name):
                path=HERE/'row'/f'{name}.vive'
                checked=load(path,self.library())
                expected=row(path.read_text(),self.library())
                self.assertEqual(emit_unit(checked,'finish')[0],expected.emit()[0])
                self.assertEqual(operation_contract(checked,'finish')['result_fields'],
                                 expected.contract()['result_fields'])
        # This fixture's provider has no ambient measurement helper. Public
        # admission must not invent it or search another provider for a match.
        with self.assertRaises(Diagnostic) as caught:
            load(HERE/'row/ambient.vive',self.library())
        self.assertEqual(caught.exception.code,'S_TREE_BIND')

    def test_shared_prepass_preserves_depth_and_expansion_budgets(self):
        source='return (first:1, second:2);'
        for _ in range(31):source='core.fixture_choice() both { '+source+' }'
        # Parsing visits each authored shared body once, not 2^31 leaves.
        text='module settlement; finish = core.close_ready() { '+source+' }'
        ast=parse(text)
        self.assertEqual(ast['declarations'][0]['body']['kind'],'operation')
        with self.assertRaises(Diagnostic) as error:row(text,self.library())
        self.assertEqual(error.exception.code,'S_LIMIT')
        self.assertIn('expanded',error.exception.message)
        text=text.replace('return (first:1, second:2);','core.fixture_choice() both { core.fixture_choice() both { return (first:1, second:2); } }')
        with self.assertRaises(Diagnostic) as error:row(text,self.library())
        self.assertEqual(error.exception.code,'S_LIMIT')

    def test_frame_limit_accepts_boundary_and_rejects_one_more_slot(self):
        # Root and consumed Ready still occupy two frame slots. Each literal
        # result adds a set; two outer returns take the action count to 256.
        values=', '.join(f'field{i:03}:1' for i in range(254))
        source='module settlement; finish = core.close_ready() { return ('+values+'); }'
        self.assertEqual(len(row(source,self.library()).roles('ok')),255)
        with self.assertRaises(Diagnostic) as error:
            row(source.replace('); }',', extra:1); }'),self.library())
        self.assertEqual(error.exception.code,'S_LIMIT')

if __name__=='__main__':unittest.main()
