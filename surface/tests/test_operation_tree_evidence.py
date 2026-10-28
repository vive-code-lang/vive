"""Retain independent observations and genuine query receipts for nested plans."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.settlement.evidence import validate

ROOT=Path(__file__).resolve().parents[2]
RESULTS=ROOT/'docs/spec/results'


class OperationTreeEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records=[json.loads((RESULTS/name).read_text()) for name in
            ('surface-nested-operation-runtime.json','surface-nested-operation-generation.json')]

    def test_both_profiles_equal_actual_replayed_controls(self):
        replay=json.loads((RESULTS/'surface-nested-operation-controls.json').read_text())
        self.assertEqual(len(replay['profiles']),2)
        for generation,(record,profile) in enumerate(zip(self.records,replay['profiles'],strict=True)):
            validate(record,generation=bool(generation),planned=True)
            original=json.loads((RESULTS/profile['base_report']).read_text())
            self.assertEqual(set(profile['replace_top_level']),{'source_revision','core_tools_built_from'})
            control={**original,**profile['replace_top_level']}
            validate(control,generation=bool(generation))
            self.assertEqual(record['source_revision'],control['source_revision'])
            self.assertEqual(record['observations'],control['observations'])

    def test_query_omission_and_forged_boundary_fail(self):
        for mutation in ('missing-query','wrong-option','private-authority','changed-mask','changed-type','changed-anchor'):
            record=deepcopy(self.records[1])
            query=next(c for c in record['commands'] if c['label']=='baseline-provider-query')
            if mutation=='missing-query': record['commands'].remove(query)
            elif mutation=='wrong-option': query['argv'][-2]='--engine'
            else:
                interface=json.loads(query['stdout'])
                proc=next(p for p in interface['procedures'] if p['name']=='recycle')
                if mutation=='private-authority':
                    next(n for n in interface['nominals'] if n['name']=='Ready')['constructible']=True
                elif mutation=='changed-mask': proc['formals'][1]['err']=True
                elif mutation=='changed-type': proc['formals'][2]['ty']['name']='LateAck'
                else: proc['formals'][2]['loanFrom']='different'
                query['stdout']=json.dumps(interface)
            with self.subTest(mutation=mutation),self.assertRaises((AssertionError,KeyError)):
                validate(record,generation=True,planned=True)

    def test_forged_generation_denial_and_public_claim_fail(self):
        for mutation in ('constant-generation','no-denial','missing-mutant','public-source','dirty-source'):
            record=deepcopy(self.records[1])
            if mutation=='constant-generation':
                rows=record['observations']['baseline-reference']
                for row in rows:
                    if row['inputs'][0]==7: row['words'][2]=1
                next(c for c in record['commands'] if c['label']=='baseline-reference')['stdout']='\n'.join(map(json.dumps,rows))+'\n'
            elif mutation=='no-denial': record['observations']['baseline-sanitized'].pop()
            elif mutation=='missing-mutant': del record['observations']['constant-generation-reference']
            elif mutation=='public-source': record['source_kind']='Surface source with nested calls'
            else: record['working_changes']=[' M operation_trees.py']
            with self.subTest(mutation=mutation),self.assertRaises((AssertionError,KeyError)):
                validate(record,generation=True,planned=True)


if __name__=='__main__': unittest.main()
