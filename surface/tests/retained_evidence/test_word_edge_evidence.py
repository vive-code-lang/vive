"""Retained edge runtime coverage and corruption controls."""
from copy import deepcopy
import json
import unittest

from surface.tests.retained_evidence.word_reports import RuntimeReportCase, ROOT, edit_row


class WordEdgeEvidence(RuntimeReportCase, unittest.TestCase):
    validator_module = "surface.tests.libraries.multi-output.edge-values.evidence"
    report = "docs/research/results/structured-word-calls/edge-values/qualification.json"

    def test_native_observer_catches_publication_and_rejects_wrong_framing(self):
        report=json.loads((ROOT / self.report).with_name('observer-controls.json').read_text())
        self.validator.validate_observer(report)
        for defect in ('missing','exit','source'):
            changed=deepcopy(report)
            if defect=='missing':changed['commands'].pop()
            elif defect=='exit':changed['commands'][1]['exit_code']=0
            else:changed['subjects'][0]['source']=changed['subjects'][0]['source'].replace('*out0=0;','')
            with self.subTest(defect=defect),self.assertRaises((AssertionError,KeyError)):
                self.validator.validate_observer(changed)

    def test_deferred_literals_and_empty_arity(self):
        with self.corrupted('deferred') as data:
            data['deferred_original_literals'] = 0
        with self.corrupted('empty-arity') as data:
            edit_row(data, 'subjects', lambda s: s['inputs'] == 0)['inputs'] = 1


if __name__ == "__main__":
    unittest.main()
