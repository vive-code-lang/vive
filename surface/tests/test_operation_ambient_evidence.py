"""Keep ambient custody and new provider duties visible in retained evidence."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.operations.settlement.evidence import validate
from surface.tests.operations.settlement.nested.ambient.evidence import validate_edits

ROOT=Path(__file__).resolve().parents[2]
RESULTS=ROOT/'docs/spec/results'


class OperationAmbientEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.control=json.loads((RESULTS/'surface-operation-ambient-control.json').read_text())
        cls.plan=json.loads((RESULTS/'surface-operation-ambient-plan.json').read_text())
        cls.edits=json.loads((RESULTS/'surface-operation-provider-edits.json').read_text())

    def test_same_ambient_observations_and_fresh_provider_edits(self):
        validate(self.control,ambient=True);validate(self.plan,ambient=True,planned=True)
        self.assertEqual(self.control['observations'],self.plan['observations'])
        self.assertEqual(self.control['source_revision'],self.plan['source_revision'])
        validate_edits(self.edits)

    def test_stale_metadata_and_lost_duty_evidence_reject(self):
        for mutation in ('cached-query','incomplete-repair','missing-invalid-query','stale-client-admitted','constructor-grant','native-claim'):
            record=deepcopy(self.edits)
            if mutation=='cached-query':
                before=next(c for c in record['commands'] if c['label']=='compiled-before-query')
                next(c for c in record['commands'] if c['label']=='compiled-added-query')['stdout']=before['stdout']
            elif mutation=='incomplete-repair':record['plan_rejections'].pop()
            elif mutation=='missing-invalid-query':record['commands']=[c for c in record['commands'] if c['label']!='compiled-invalid-query']
            elif mutation=='stale-client-admitted':next(c for c in record['commands'] if c['label']=='compiled-stale-client-check')['exit_code']=0
            elif mutation=='constructor-grant':
                row=next(c for c in record['commands'] if c['label']=='compiled-added-query')
                query=json.loads(row['stdout']);next(n for n in query['nominals'] if n['name']=='Ready')['constructible']=True
                row['stdout']=json.dumps(query)
            else:record['native_execution']=True
            with self.subTest(mutation=mutation),self.assertRaises((AssertionError,KeyError)):validate_edits(record)

    def test_forced_cross_module_refusal_preserves_the_mandatory_duty(self):
        records=[]
        for mode,planned in (('direct',False),('plan',True)):
            record=json.loads((RESULTS/f'surface-operation-ambient-refusal-{mode}.json').read_text())
            validate(record,ambient=True,planned=planned,ambient_refusal=True);records.append(record)
            with self.assertRaises(AssertionError):validate(record,ambient=True,planned=planned)
        self.assertEqual(records[0]['observations'],records[1]['observations'])
        self.assertEqual(records[1]['observations'],self.plan['observations'])

    def test_actual_replays_after_reference_extraction(self):
        replay=json.loads((RESULTS/'surface-operation-reference-extraction.json').read_text())
        self.assertEqual(len(replay['profiles']),3)
        for profile in replay['profiles']:
            self.assertEqual(set(profile['replace_top_level']),{'source_revision','core_tools_built_from'})
            base=profile['base_report'];record=json.loads((RESULTS/base).read_text())
            ambient=base in ('surface-operation-ambient-plan.json','surface-operation-ambient-refusal-plan.json')
            validate({**record,**profile['replace_top_level']},planned=True,ambient=ambient,generation=not ambient,
                     ambient_refusal=base=='surface-operation-ambient-refusal-plan.json')


if __name__=='__main__':unittest.main()
