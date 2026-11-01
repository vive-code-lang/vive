"""Bounded Bool/empty-input execution, observer and receipt controls."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence=importlib.import_module('surface.tests.libraries.multi-output.edge-values.evidence')
REPORT=Path(__file__).resolve().parents[3]/'docs/research/results/structured-word-calls/edge-values/qualification.json'


def read():return json.loads(REPORT.read_text())


class WordEdgeEvidence(unittest.TestCase):
    def test_native_observer_catches_publication_and_rejects_wrong_framing(self):
        report=json.loads(REPORT.with_name('observer-controls.json').read_text())
        evidence.validate_observer(report)
        for defect in ('missing','exit','source'):
            changed=deepcopy(report)
            if defect=='missing':changed['commands'].pop()
            elif defect=='exit':changed['commands'][1]['exit_code']=0
            else:changed['subjects'][0]['source']=changed['subjects'][0]['source'].replace('*out0=0;','')
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                evidence.validate_observer(changed)

    def test_complete_bounded_bool_and_empty_input_matrix_has_every_literal_and_native_profile(self):
        evidence.validate(read())

    def test_archiving_preserves_every_command_source_api_map_and_observation(self):
        original=evidence.expand(read());archived=evidence.archive(original)
        self.assertEqual(evidence.expand(archived),original)

    def test_missing_work_false_authority_and_weaker_sanitizers_are_rejected(self):
        raw=evidence.expand(read())
        for defect in ('command','subject','guard-case','authority','sanitizer','deferred','empty-arity'):
            data=deepcopy(raw)
            if defect=='command':data['commands'].pop()
            elif defect=='subject':data['subjects'].pop()
            elif defect=='guard-case':data['subjects'][0]['cases'].pop()
            elif defect=='authority':
                surface=data['surface'][0];surface['public_admission']=True
                command=next(c for c in data['commands'] if c['label']==surface['subject']+'-emit')
                reply=json.loads(command['stdout']);reply['public_admission']=True;command['stdout']=json.dumps(reply)
            elif defect=='deferred':data['deferred_original_literals']=0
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
