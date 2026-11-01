"""Incomplete tools and successful queries cannot impersonate byte admission."""
from copy import deepcopy
import json
from pathlib import Path
import unittest

from surface.tests.retained_evidence import byte_closed_evidence as evidence

REPORT = Path(__file__).resolve().parents[3] / 'docs/research/results/borrowed-byte-calls/admission/closed-tools.json'


class ClosedByteTools(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = json.loads(REPORT.read_text())

    def test_all_frozen_closed_routes_and_actual_core_roles(self):
        evidence.validate(deepcopy(self.original))

    def test_missing_commands_cases_or_query_roles_are_rejected(self):
        for defect in ('commands', 'cases', 'roles'):
            data = deepcopy(self.original)
            if defect == 'roles':
                target = next(p for p in data['interface']['procedures'] if p['name'] == 'av1_sized_obu_header')
                target['formals'].pop()
                next(c for c in data['commands'] if c['label'] == 'provider-query')['stdout'] = json.dumps(data['interface'])
            else:
                data[defect].pop()
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_inspection_or_query_cannot_claim_source_or_runtime_admission(self):
        for defect in ('inspection', 'query', 'admission', 'runtime'):
            data = deepcopy(self.original)
            if defect == 'admission':
                data['normal_byte_admission'] = True
            elif defect == 'runtime':
                data['runtime_execution'] = 'passed'
            else:
                action = 'inspect' if defect == 'inspection' else 'core-api'
                row = next(r for r in data['cases'] if r['form'] == 'root' and r['action'] == action)
                row['reply']['validation'] = 'surface-check-passed'
                next(c for c in data['commands'] if c['label'] == 'root-' + action)['stdout'] = json.dumps(row['reply'])
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_changed_source_permission_publication_or_wrong_edit_token_is_rejected(self):
        for defect in ('source', 'permission', 'publication', 'token'):
            data = deepcopy(self.original)
            if defect == 'token':
                argv = next(c for c in data['commands'] if c['label'] == 'root-apply')['argv']
                argv[argv.index('--expect') + 1] = '0' * 40
            else:
                row = data['cases'][0]
                if defect == 'source':row['source_after'] += '\n// changed\n'
                elif defect == 'permission':row['source_mode'] = 0o600
                else:row['absent_products'] = []
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
