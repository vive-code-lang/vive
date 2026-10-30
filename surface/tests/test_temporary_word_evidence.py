"""An experimental emitter cannot inherit a pass from changed or missing receipts."""
import importlib
import json
from pathlib import Path
import unittest

ROOT=Path(__file__).resolve().parents[2]
REPORTS=ROOT/'docs/research/results/temporary-words'
e=importlib.import_module('surface.tests.temporary-words.evidence')
f=importlib.import_module('surface.tests.resources.failure-scope.evidence')


def read(name):return json.loads((REPORTS/(name+'.json')).read_text())


class TemporaryWordEvidence(unittest.TestCase):
    def test_scalar_receipts_replay_frozen_histories(self):
        for name in ('baseline','candidate','postmerge-loops','consumed-ok','consumed-err','consumed-both','singletons'):
            with self.subTest(suite=name):e.validate_scalar(read(name))

    def test_experimental_resource_receipts_cannot_claim_normal_emission(self):
        for name in ('resources','neighbors'):
            data=read(name);f.validate_temporary(data)
            with self.assertRaises(AssertionError):f.validate_normal(data)
            data['format']='failure-scope-normal-cli-v1';data['qualification_route']='normal-cli-v1'
            with self.assertRaises(AssertionError):f.validate_normal(data)

    def test_owners_and_mutations_match_actual_frozen_observations(self):
        e.validate_owners(read('owners'));e.validate_mutations(read('mutations'))

    def test_missing_wrong_or_uninstrumented_scalar_receipts_fail(self):
        for defect in ('missing','value','fault','sanitizer','route','size','tools'):
            data=read('candidate');rows={r['label']:r for r in data['commands']}
            if defect=='missing':data['runs'].pop()
            elif defect in ('value','fault'):
                row=rows['inline-faulted-reference'];values=[json.loads(x) for x in row['stdout'].splitlines()]
                if defect=='value':values[0]['words']=[0,0]
                else:values[2]['fault']=None
                row['stdout']='\n'.join(json.dumps(x) for x in values)+'\n'
            elif defect=='sanitizer':rows['inline-faulted-sanitized-build']['argv'].remove('-fno-sanitize-recover=all')
            elif defect=='route':data['emitter']='baseline'
            elif defect=='size':data['runs'][0]['sizes']['O2']['text_bytes']-=1
            else:data['core_tools_built_from']='0'*40
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                e.validate_scalar(data)

    def test_false_mutation_detection_and_missing_native_controls_fail(self):
        for defect in ('claim','missing','refusal','behavior'):
            data=read('mutations')
            if defect=='claim':data['controls'][0]['detected']=True
            elif defect=='missing':data['controls'].pop()
            else:
                rows={r['label']:r for r in data['commands']}
                if defect=='refusal':rows['inline-missing-drop-admit']['exit_code']=0
                else:rows['inline-missing-snapshot-O2-run']['stdout']=rows['inline-baseline-O2-run']['stdout']
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                e.validate_mutations(data)

    def test_lost_resource_finalization_and_modified_output_fail(self):
        for name in ('resources','neighbors'):
            data=read(name);data['runs'].pop()
            with self.subTest(suite=name),self.assertRaises(AssertionError):f.validate_temporary(data)
        data=read('owners');data['runs']['owner-loops']['native']['shared-run-O2'][0]['observed']['finalizations']=0
        with self.assertRaises(AssertionError):e.validate_owners(data)
        data=read('owners');data['runs']['retained']['native']['shared-O2'][0]['observed']['words']=[99]
        with self.assertRaises(AssertionError):e.validate_owners(data)
