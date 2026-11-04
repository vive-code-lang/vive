"""Retained argument runtime coverage and corruption controls."""
import unittest

from surface.tests.retained_evidence.word_reports import RuntimeReportCase


class WordArgumentEvidence(RuntimeReportCase, unittest.TestCase):
    validator_module = "surface.tests.libraries.multi-output.admission.argument_evidence"
    report = "docs/research/results/structured-word-calls/admission/arguments.json"

    def test_reference_mode_arity_and_observer(self):
        with self.corrupted('reference-mode') as data:
            data['reference_mode'] = 'unprepared'
        with self.corrupted('empty-arity') as data:
            next(s for s in data['subjects'] if s['inputs'] == 0)['inputs'] = 1
        with self.corrupted('observer') as data:
            row = data['subjects'][0]
            row['observer'] = row['observer'].replace('bool vive_arguments', 'void vive_arguments')


if __name__ == "__main__":
    unittest.main()
