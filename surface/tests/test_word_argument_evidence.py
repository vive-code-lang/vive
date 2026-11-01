"""Argument, snapshot, native ABI and complete execution receipt controls."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.libraries.multi-output.admission.argument_evidence')
REPORT=Path(__file__).resolve().parents[2]/'docs/research/results/structured-word-calls/admission/arguments.json'


def read():return json.loads(REPORT.read_text())


class WordArgumentEvidence(unittest.TestCase):
    def test_complete_argument_and_snapshot_matrix_has_every_literal_and_native_profile(self):
        evidence.validate(read())

    def test_archiving_preserves_every_command_source_api_map_and_observation(self):
        original=evidence.expand(read());archived=evidence.archive(original)
        self.assertEqual(evidence.expand(archived),original)

    def test_missing_work_false_authority_and_weaker_sanitizers_are_rejected(self):
        raw=evidence.expand(read())
        for defect in ('command','subject','guard-case','authority','sanitizer','reference-mode','empty-arity','observer'):
            data=deepcopy(raw)
            if defect=='command':data['commands'].pop()
            elif defect=='subject':data['subjects'].pop()
            elif defect=='guard-case':data['subjects'][0]['cases'].pop()
            elif defect=='authority':
                surface=data['surface'][0];surface['public_admission']=True
                command=next(c for c in data['commands'] if c['label']==surface['subject']+'-emit')
                reply=json.loads(command['stdout']);reply['public_admission']=True;command['stdout']=json.dumps(reply)
            elif defect=='reference-mode':data['reference_mode']='unprepared'
            elif defect=='observer':data['subjects'][0]['observer']=data['subjects'][0]['observer'].replace('bool vive_arguments','void vive_arguments')
            elif defect=='empty-arity':
                subject=next(s for s in data['subjects'] if s['inputs']==0)
                subject['inputs']=1
            else:
                command=next(c for c in data['commands'] if c['label'].endswith('-sanitized-build'))
                command['argv'].remove('-fno-sanitize-recover=all')
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate(data)

    def test_wrong_native_answer_and_invalid_pool_reference_are_rejected(self):
        data=evidence.expand(read());row=next(r for r in data['runs'] if r['receiver']=='native')
        row['observed'][0]['words'][0]^=1
        command=next(c for c in data['commands'] if c['label']==row['subject']+'-'+row['mode'])
        command['stdout']='\n'.join(json.dumps(v) for v in row['observed'])+'\n'
        with self.assertRaises((AssertionError,KeyError)):evidence.validate(data)
        data=read();data['runs'][0]['observed_receipt']=False
        with self.assertRaises(AssertionError):evidence.expand(data)


if __name__=='__main__':unittest.main()
