"""Normal admission retains independent runtime, tooling and artifact receipts."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

runtime=importlib.import_module('surface.tests.resources.failure-scope.loops.evidence')
tools=importlib.import_module('surface.tests.resources.failure-scope.loops.admission.evidence')
ROOT=Path(__file__).resolve().parents[2]/'docs/research/results/module-failure-loops/normal'


def read(name):
    return json.loads((ROOT/(name+'.json')).read_text())


class NormalLoopEvidence(unittest.TestCase):
    def test_runtime_archives_preserve_every_process_and_literal_observation(self):
        names=['runtime','malformed','narrow','shadow','nested','wrong-break','wrong-shadow','wrong-nested','explicit']
        records={name:runtime.expand(read(name)) for name in names}
        for data in records.values():
            runtime.validate(data)
            self.assertEqual(runtime.expand(runtime.archive(data)),data)
        self.assertEqual(sum(r['reference_observations'] for r in records.values()),208)
        self.assertEqual(sum(r['native_observations'] for r in records.values()),624)
        self.assertEqual(records['runtime']['runs'],records['explicit']['runs'])

    def test_missing_histories_wrong_api_maps_and_mutant_answers_refuse(self):
        for defect in ('history','api','map','mutant'):
            data=runtime.expand(read('wrong-shadow' if defect=='mutant' else 'runtime'))
            if defect=='history':data['runs'].pop()
            elif defect=='api':data['surface'][0]['api']['domains']['Byte']=[0,64]
            elif defect=='map':data['surface'][0]['mappings']['mappings']=[]
            else:data['controls'][0]['intended']['value']=5
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                runtime.validate(data)

    def test_public_tools_and_freshness_keep_their_actual_authority(self):
        tools.validate_normal(read('public-tools'))
        tools.validate_freshness(read('freshness'))
        for defect in ('missing-command','false-authority','accepted-stale','wrong-grant'):
            data=deepcopy(read('public-tools' if defect in ('missing-command','false-authority') else 'freshness'))
            if defect=='missing-command':data['commands'].pop()
            elif defect=='false-authority':
                row=next(r for r in data['commands'] if r['label'].endswith('-context'))
                reply=json.loads(row['stdout']);reply['experimental']=True;row['stdout']=json.dumps(reply)
            elif defect=='accepted-stale':next(r for r in data['commands'] if r['label']=='keep-stale-retry')['exit_code']=0
            else:next(r for r in data['commands'] if r['label']=='keep-inline-granted')['argv'][-1]='$RUNS/keep/client.vive'
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                (tools.validate_normal if defect in ('missing-command','false-authority') else tools.validate_freshness)(data)

    def test_size_claim_requires_all_matched_receipts_and_dependency_sets(self):
        raw=read('artifacts');tools.validate_artifacts(raw)
        for defect in ('missing-row','invented-size','dependency','regression'):
            data=deepcopy(raw)
            if defect=='missing-row':data['native'].pop()
            elif defect=='invented-size':data['native'][0]['normal']['text_bytes']-=1
            elif defect=='dependency':data['native'][0]['normal']['needed']=[]
            else:data['size_gate']['no_text_regression']=False
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                tools.validate_artifacts(data)


if __name__=='__main__':unittest.main()
