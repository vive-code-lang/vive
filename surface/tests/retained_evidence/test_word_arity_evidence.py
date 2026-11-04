"""Retained arity runtime coverage and corruption controls."""
from importlib import import_module
import json
import unittest

from surface.tests.retained_evidence.word_reports import RuntimeReportCase, ROOT


class WordArityEvidence(RuntimeReportCase, unittest.TestCase):
    validator_module = "surface.tests.libraries.multi-output.arities.evidence"
    report = "docs/research/results/structured-word-calls/arities/qualification.json"

    def test_original_matrix(self):
        legacy = import_module('surface.tests.libraries.multi-output.evidence')
        legacy.validate(json.loads((ROOT / self.report).with_name('legacy.json').read_text()))


if __name__ == "__main__":
    unittest.main()
