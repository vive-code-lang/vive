"""Private profile evidence cannot impersonate normal admission or skip controls."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.retained_evidence import byte_candidate_evidence as evidence

REPORT = Path(__file__).resolve().parents[3] / 'docs/research/results/borrowed-byte-calls/admission/candidate-runtime.json'


class ByteCandidateEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = json.loads(REPORT.read_text())

    def test_complete_candidate_and_legacy_receipts(self):
        evidence.validate(deepcopy(self.original))

    def test_provider_edits_and_revision_substitution_are_rejected(self):
        for defect in ('provider', 'source_revision', 'core_tools_built_from'):
            data = deepcopy(self.original)
            if defect == 'provider':
                data['providers'][0]['source'] += '\n# substituted provider\n'
            else:
                data[defect] = '0' * 40
            with self.subTest(defect=defect), self.assertRaises(AssertionError):
                evidence.validate(data)

    def test_missing_work_or_changed_freezes_are_rejected(self):
        for defect in ('commands', 'artifacts', 'observations', 'refusals', 'legacy', 'freeze'):
            data = deepcopy(self.original)
            if defect == 'freeze':
                data['freezes']['candidate.json'] = '0' * 40
            else:
                data[defect].pop()
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_no_implicit_window_or_lost_guard_publication_can_pass(self):
        mutations = [
            ('no-provider-root-inline-ordinary-O0-left-inverted-unused', dict(ok=False, words=[])),
            ('provider-module-inline-ordinary-O0-left-inverted', dict(ok=True, words=[1, 0])),
            ('no-provider-root-inline-ordinary-O0-left-bad-domain-first', dict(ok=True, words=[1])),
            ('provider-root-inline-ordinary-O0-left-bad-domain-last', dict(ok=False, words=[0, 0]))]
        for label, reply in mutations:
            data = deepcopy(self.original)
            next(c for c in data['commands'] if c['label'] == label)['stdout'] = json.dumps(reply)
            with self.subTest(label=label), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_profile_type_identity_source_and_sanitizer_changes_are_rejected(self):
        for defect in ('normal', 'access', 'resource', 'source', 'sanitizer'):
            data = deepcopy(self.original)
            if defect == 'normal':
                data['normal_byte_admission'] = True
            elif defect == 'access':
                data['artifacts'][0]['api']['functions']['run']['access'] = {'input': 'edit'}
            elif defect == 'resource':
                row = next(r for r in data['legacy'] if r['subject'] == 'resource-identity-run-inline-ordinary')
                row['candidate_api']['profile'] = 'scalar-0-readonly-bytes'
            elif defect == 'source':
                data['artifacts'][0]['files']['source.vive'] += '\n// changed\n'
            else:
                row = next(c for c in data['commands'] if c['label'] == 'provider-module-inline-ordinary-sanitized-build')
                row['argv'].remove('-fno-sanitize-recover=all')
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
