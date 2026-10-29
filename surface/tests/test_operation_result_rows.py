"""Canonical result rows are checked against frozen explicit-header controls."""
from copy import deepcopy
from functools import partial
import json
from pathlib import Path
import unittest

from surface.compiler.core_calls import CoreLibrary
from surface.compiler.frontend import Diagnostic
from surface.compiler.operation_source import parse, elaborate, probe

ROOT=Path(__file__).resolve().parents[2]
HERE=ROOT/'surface/tests/operations/settlement/nested/source'
row=partial(probe,result_mode='canonical-row')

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
        return CoreLibrary(ROOT/'core/bench/resource/owned-read/protocol.vive',interface)

    def test_sixteen_frozen_refusals(self):
        self.assertEqual(len(self.corpus['refusals']),16)
        for case in self.corpus['refusals']:
            with self.subTest(case=case['id']),self.assertRaises(Diagnostic) as error:
                row(case['source'],self.library(),source_name='row.vive')
            self.assertEqual(error.exception.code,case['code'],case['id'])
            self.assertEqual(error.exception.token.source,'row.vive')

    def test_fixed_row_matches_independently_written_header_and_permutation(self):
        explicit=probe(self.corpus['header_control'],self.library())
        for source in (self.corpus['source'],self.corpus['permuted']):
            unit=row(source,self.library())
            self.assertEqual(unit.plan.boundary,explicit.plan.boundary)
            self.assertEqual(unit.plan.result_words,tuple(self.corpus['canonical_order']))
        self.assertEqual(row(self.corpus['source'],self.library()).emit()[0],explicit.emit()[0])

    def test_crossing_rename_is_a_changed_interface_not_alpha_renaming(self):
        original=row(self.corpus['source'],self.library())
        renamed=row(self.corpus['crossing_rename'],self.library())
        self.assertEqual(renamed.plan.result_words,tuple(self.corpus['crossing_order']))
        self.assertNotEqual(original.plan.boundary,renamed.plan.boundary)
        # Authored assignment remains first value -> renamed zeta, second -> second.
        # Independent native expectation for this change is [2,1], not [1,2].

    def test_distinct_values_in_both_nested_outcomes_share_one_row(self):
        source=self.corpus['distinct_branches']['source']
        control=source.replace('finish =','finish -> (first, second) =')
        self.assertEqual(row(source,self.library()).emit()[0],probe(control,self.library()).emit()[0])
        for old,new in [('first:7, second:11','second:11, first:7'),('first:13, second:19','second:19, first:13')]:
            self.assertEqual(row(source.replace(old,new),self.library()).plan.boundary,row(source,self.library()).plan.boundary)

    def test_provider_discovery_and_unrelated_names_cannot_capture_row(self):
        source=(HERE/'row/generation.vive').read_text()
        ast=parse(source,result_mode='canonical-row');expected=elaborate(ast,self.library())
        interface=deepcopy(self.interface)
        unrelated=deepcopy(next(p for p in interface['procedures'] if p['name']=='close_ready'))
        unrelated['name']='unrelated';next(f for f in unrelated['formals'] if f['name']=='ready')['name']='revision'
        interface['procedures'].append(unrelated);interface['procedures'].reverse()
        for proc in interface['procedures']:proc['formals'].reverse()
        changed=elaborate(ast,self.library(interface))
        self.assertEqual(changed.plan.result_words,('reused','revision'))
        self.assertEqual(changed.plan.boundary.roles('ok'),expected.plan.boundary.roles('ok'))
        self.assertEqual(expected.emit()[0],probe(source.replace('finish =','finish -> (reused, revision) ='),self.library()).emit()[0])

    def test_legacy_membership_and_public_named_rows_keep_their_contracts(self):
        from surface.compiler.modules import load
        legacy=(HERE/'legacy-return.vive').read_text()
        self.assertEqual(row(legacy,self.library()).emit()[0],probe(legacy,self.library()).emit()[0])
        self.assertFalse(row(legacy,self.library()).plan.result_words)
        for name in ('inferred','explicit','generation'):
            with self.subTest(name=name):
                path=HERE/'row'/f'{name}.vive'
                checked=load(path,self.library())
                expected=row(path.read_text(),self.library())
                self.assertEqual(checked.emit_unit('finish')[0],expected.emit()[0])
                self.assertEqual(checked.operation_contract('finish')['result_fields'],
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
        ast=parse(text,result_mode='canonical-row')
        self.assertEqual(tuple(t.text for t in ast.result_words),('first','second'))
        with self.assertRaises(Diagnostic) as error:elaborate(ast,self.library())
        self.assertEqual(error.exception.code,'S_LIMIT')
        self.assertIn('expanded',error.exception.message)
        text=text.replace('return (first:1, second:2);','core.fixture_choice() both { core.fixture_choice() both { return (first:1, second:2); } }')
        with self.assertRaises(Diagnostic) as error:parse(text,result_mode='canonical-row')
        self.assertEqual(error.exception.code,'S_LIMIT')

    def test_frame_limit_accepts_boundary_and_rejects_one_more_slot(self):
        # Root and consumed Ready still occupy two frame slots. Each literal
        # result adds a set; two outer returns take the action count to 256.
        values=', '.join(f'field{i:03}:1' for i in range(254))
        source='module settlement; finish = core.close_ready() { return ('+values+'); }'
        self.assertEqual(len(row(source,self.library()).plan.slots),256)
        with self.assertRaises(Diagnostic) as error:
            row(source.replace('); }',', extra:1); }'),self.library())
        self.assertEqual(error.exception.code,'S_LIMIT')

if __name__=='__main__':unittest.main()
