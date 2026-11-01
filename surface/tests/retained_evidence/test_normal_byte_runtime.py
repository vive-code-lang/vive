"""Original AV1 values and edited Source must agree with every retained run."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.retained_evidence import byte_normal_runtime_evidence as evidence

REPORT = Path(__file__).resolve().parents[3] / 'docs/research/results/borrowed-byte-calls/admission/normal-runtime.json'


class NormalByteRuntimeEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = json.loads(REPORT.read_text())

    def test_complete_normal_original_and_edited_runtime(self):
        evidence.validate(deepcopy(self.original))

    def test_missing_work_or_changed_oracle_freeze_is_rejected(self):
        for defect in ('commands', 'artifacts', 'observations', 'freeze'):
            data = deepcopy(self.original)
            if defect == 'freeze':
                key = next(k for k in data['extra_freezes'] if k.endswith('headers.bin'))
                data['extra_freezes'][key] = '0' * 40
            else:data[defect].pop()
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_changed_edited_source_call_strategy_or_edit_token_is_rejected(self):
        for defect in ('source', 'strategy', 'token'):
            data = deepcopy(self.original)
            if defect == 'source':
                next(a for a in data['artifacts'] if a['subject'] == 'no-provider-root-inline-edited')['source'] += '\n// changed\n'
            else:
                label = 'no-provider-root-inline-edited-' + ('emit' if defect == 'strategy' else 'apply')
                argv = next(c for c in data['commands'] if c['label'] == label)['argv']
                argv[argv.index('--calls' if defect == 'strategy' else '--expect') + 1] = 'shared' if defect == 'strategy' else '0' * 40
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_wrong_results_lost_sanitizers_and_truncated_tape_counts_are_rejected(self):
        for defect in ('native', 'reference', 'sanitizer', 'tape'):
            data = deepcopy(self.original)
            if defect == 'native':
                row = next(c for c in data['commands'] if c['label'] == 'provider-run-inline-edited-O0-left-selected')
                row['stdout'] = json.dumps(dict(ok=True, words=[1, 0, 1, 3]))
            elif defect == 'reference':
                row = next(c for c in data['commands'] if c['label'] == 'provider-run-inline-edited-reference')
                reply = json.loads(row['stdout']);reply['unchanged_memory'] -= 1;row['stdout'] = json.dumps(reply)
            elif defect == 'sanitizer':
                row = next(c for c in data['commands'] if c['label'] == 'av1-inline-header-sanitized-build')
                row['argv'].remove('-fno-sanitize-recover=all')
            else:
                row = next(c for c in data['commands'] if c['label'] == 'av1-inline-header-O0-original')
                values = list(map(int, row['stdout'].split()));values[0] -= 1;row['stdout'] = ' '.join(map(str, values))
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
