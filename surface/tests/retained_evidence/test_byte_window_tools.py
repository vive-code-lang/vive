"""Missing guarded observations and incorrect translations cannot qualify a fix."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.retained_evidence import byte_window_evidence as evidence

REPORT = Path(__file__).resolve().parents[3] / 'docs/research/results/borrowed-byte-calls/window-outcomes.json'


class ByteWindowEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = json.loads(REPORT.read_text())

    def test_complete_frozen_reference_native_and_wrong_control_receipts(self):
        evidence.validate(deepcopy(self.original))

    def test_missing_work_source_identity_or_sanitizer_flags_is_rejected(self):
        for defect in ('commands', 'artifacts', 'observations', 'freeze', 'source', 'sanitizer'):
            data = deepcopy(self.original)
            if defect in ('commands', 'artifacts', 'observations'):
                data[defect].pop()
            elif defect == 'freeze':
                data['freezes']['guards.json'] = '0' * 40
            elif defect == 'source':
                data['source'] += '\n// changed\n'
            else:
                command = next(c for c in data['commands'] if c['label'] == 'inline-ordinary-run-sanitized-build')
                command['argv'].remove('-fno-sanitize-recover=all')
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_invalid_ignored_payload_or_wrong_translation_cannot_pass(self):
        for defect in ('ignored', 'wrong-reference', 'wrong-native', 'false-publication'):
            data = deepcopy(self.original)
            if defect == 'ignored':
                command = next(c for c in data['commands'] if c['label'] == 'guard-inline-ordinary-ignore-O0-left-selected')
                command['stdout'] = json.dumps(dict(ok=True, words=[1]))
            elif defect == 'wrong-reference':
                command = next(c for c in data['commands'] if c['label'] == 'wrong-refusal-tag-reference-ordinary-refusal')
                command['exit_code'] = 0
                command['stdout'], command['stderr'] = '{}', ''
            elif defect == 'wrong-native':
                command = next(c for c in data['commands'] if c['label'] == 'lost-selected-payload-O0-left-selected')
                command['stdout'] = json.dumps(dict(ok=True, words=[1, 2, 1, 3]))
            else:
                command = next(c for c in data['commands'] if c['label'] == 'inline-ordinary-run-O0-left-outside')
                command['stdout'] = json.dumps(dict(ok=False, words=[0, 0, 0, 0]))
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_internal_receipts_cannot_widen_profiles_or_publish_helpers(self):
        for defect in ('normal', 'core', 'api', 'privacy'):
            data = deepcopy(self.original)
            if defect == 'normal':
                data['normal_byte_admission'] = True
            elif defect == 'core':
                data['core_implementation_changes'] = True
            elif defect == 'api':
                data['artifacts'][0]['api']['profile'] = 'scalar-0'
            else:
                data['artifacts'][0]['core'] = data['artifacts'][0]['core'].replace('private proc ', 'proc ')
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
