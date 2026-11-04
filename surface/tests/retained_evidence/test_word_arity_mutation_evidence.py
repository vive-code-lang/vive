"""Retained arity mutation receipts and corruption controls."""
import unittest

from surface.tests.retained_evidence.word_reports import MutationReportCase


class WordArityMutationEvidence(MutationReportCase, unittest.TestCase):
    validator_module = "surface.tests.libraries.multi-output.arities.mutation_evidence"
    report = "docs/research/results/structured-word-calls/arities/admitted-mutations.json"


if __name__ == "__main__":
    unittest.main()
