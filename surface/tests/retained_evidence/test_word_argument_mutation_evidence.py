"""Retained argument mutation receipts and corruption controls."""
import json
import unittest

from surface.tests.retained_evidence.word_reports import MutationReportCase


class WordArgumentMutationEvidence(MutationReportCase, unittest.TestCase):
    validator_module = "surface.tests.libraries.multi-output.admission.argument_mutation_evidence"
    report = "docs/research/results/structured-word-calls/admission/argument-mutations.json"

    def test_wrong_emission_arity(self):
        with self.corrupted('arity') as data:
            command = next(c for c in data['commands'] if c['label'] == 'zeroed-alias-snapshot-ordinary-inline-emit')
            receipt = json.loads(command['stdout'])
            receipt['inputs'] = 64
            command['stdout'] = json.dumps(receipt)

    def test_wrong_provider_scope(self):
        with self.corrupted('provider-scope') as data:
            next(p for p in data['programs'] if p['scope'] == 'provider')['scope'] = 'wrapper'


if __name__ == "__main__":
    unittest.main()
