"""Finite runtime coverage and receipt corruption controls for word arities."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.libraries.multi-output.arities.evidence')
REPORT=Path(__file__).resolve().parents[3]/'docs/research/results/structured-word-calls/arities/qualification.json'


def read():return json.loads(REPORT.read_text())


class WordArityEvidence(unittest.TestCase):
    def test_complete_numeric_matrix_has_every_literal_and_native_profile(self):
        evidence.validate(read())
        legacy=importlib.import_module('surface.tests.libraries.multi-output.evidence')
        legacy.validate(json.loads(REPORT.with_name('legacy.json').read_text()))

    def test_archiving_preserves_every_command_source_api_map_and_observation(self):
        original=evidence.expand(read());archived=evidence.archive(original)
        self.assertEqual(evidence.expand(archived),original)

    def test_missing_work_false_authority_and_weaker_sanitizers_are_rejected(self):
        raw=evidence.expand(read())
        for defect in ('command','subject','guard-case','authority','sanitizer'):
            data=deepcopy(raw)
            if defect=='command':data['commands'].pop()
            elif defect=='subject':data['subjects'].pop()
            elif defect=='guard-case':data['subjects'][0]['cases'].pop()
            elif defect=='authority':
                surface=data['surface'][0];surface['public_admission']=True
                command=next(c for c in data['commands'] if c['label']==surface['subject']+'-emit')
                reply=json.loads(command['stdout']);reply['public_admission']=True;command['stdout']=json.dumps(reply)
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
