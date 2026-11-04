"""Retained edge mutation receipts and corruption controls."""
import json
import unittest

from surface.tests.retained_evidence.word_reports import MutationReportCase


class WordEdgeMutationEvidence(MutationReportCase, unittest.TestCase):
    validator_module = "surface.tests.libraries.multi-output.edge-values.mutation_evidence"
    report = "docs/research/results/structured-word-calls/edge-values/admitted-mutations.json"

    def test_wrong_emission_arity(self):
        with self.corrupted('arity') as data:
            command = next(c for c in data['commands'] if c['label'] == 'ignored-zero-call-elision-ordinary-inline-emit')
            receipt = json.loads(command['stdout'])
            receipt['inputs'] = 3
            command['stdout'] = json.dumps(receipt)


if __name__ == "__main__":
    unittest.main()
