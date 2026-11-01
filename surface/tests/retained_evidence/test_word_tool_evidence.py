"""Keep closed-tool replies distinct from successful language admission."""
from importlib import import_module
import json
from pathlib import Path
import unittest

evidence = import_module('surface.tests.libraries.multi-output.admission.tool_evidence')
REPORT = Path(__file__).resolve().parents[3] / 'docs/research/results/structured-word-calls/admission/closed-tools.json'


def read():
    return json.loads(REPORT.read_text())


class WordToolEvidence(unittest.TestCase):
    def test_all_actual_routes_preserve_closed_admission_and_repair_inspection(self):
        evidence.validate(read())

    def test_missing_work_changed_source_permissions_or_publication_is_rejected(self):
        for defect in ('commands', 'modules', 'reply', 'source', 'mode', 'output'):
            data = read()
            if defect in ('commands', 'modules'):
                data[defect].pop()
            elif defect == 'reply':
                data['modules'][0]['replies'].pop()
            elif defect == 'source':
                data['modules'][0]['source_after'] += '\n# changed\n'
            elif defect == 'mode':
                data['modules'][0]['source_mode_after'] = 0o600
            else:
                data['modules'][0]['replies'][0]['absent_products'] = []
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_exit_zero_cannot_be_relabelled_as_source_or_execution_authority(self):
        for defect in ('inspection', 'admission', 'query', 'diagnostic'):
            data = read()
            if defect == 'admission':
                data['normal_admission'] = True
            else:
                module = data['modules'][0]
                action = {'inspection': 'edit-inspect', 'query': 'core-api', 'diagnostic': 'check'}[defect]
                row = next(r for r in module['replies'] if r['action'] == action)
                if defect == 'inspection':
                    row['reply']['validation'] = 'surface-check-passed'
                elif defect == 'query':
                    row['reply']['procedures'] = []
                else:
                    row['reply']['diagnostic']['code'] = 'S_OTHER'
                command = next(c for c in data['commands'] if c['label'] == module['family'] + '-' + action)
                command['stdout' if command['exit_code'] == 0 else 'stderr'] = json.dumps(row['reply'])
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)


if __name__ == '__main__':
    unittest.main()
