"""Normal byte evidence must retain exact edits,grants and native observations."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.retained_evidence import byte_normal_tools_evidence as tools

REPORTS = Path(__file__).resolve().parents[3] / 'docs/research/results/borrowed-byte-calls/admission'


class NormalByteToolsEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = json.loads((REPORTS / 'normal-tools.json').read_text())

    def test_complete_normal_routes_and_freshness(self):
        tools.validate(deepcopy(self.original))

    def test_missing_work_or_changed_freeze_is_rejected(self):
        for defect in ('commands', 'cases', 'products', 'freshness', 'freeze'):
            data = deepcopy(self.original)
            if defect == 'freeze':data['freezes']['normal-tools.json'] = '0' * 40
            else:data[defect].pop()
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                tools.validate(data)

    def test_changed_source_mode_or_wrong_edit_token_is_rejected(self):
        for defect in ('source', 'mode', 'token', 'envelope'):
            data = deepcopy(self.original)
            if defect == 'source':data['cases'][0]['source_after'] += '\n// changed\n'
            elif defect == 'mode':data['cases'][0]['mode'] = 0o600
            elif defect == 'token':
                row = next(c for c in data['commands'] if c['label'] == 'no-provider-root-stale')
                row['argv'][row['argv'].index('--expect') + 1] = '0' * 40
            else:
                row = next(c for c in data['commands'] if c['label'] == 'fresh-Core-private-body-stale')
                row['stderr'] = json.dumps(dict(status='rejected', code='S_VIEW'))
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                tools.validate(data)

    def test_repair_inspection_or_target_refusal_cannot_claim_admission(self):
        for defect in ('repair', 'target', 'profile'):
            data = deepcopy(self.original)
            if defect == 'repair':
                row = next(c for c in data['commands'] if c['label'] == 'store-root-repair-inspect')
                reply = json.loads(row['stdout']);reply['core_admission'] = 'passed';row['stdout'] = json.dumps(reply)
            elif defect == 'target':
                row = next(c for c in data['commands'] if c['label'] == 'no-provider-root-target-emit-core-exports')
                row['exit_code'] = 0
            else:data['cases'][0]['api']['functions']['run']['access'] = {'input': 'edit'}
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                tools.validate(data)


if __name__ == '__main__':
    unittest.main()
