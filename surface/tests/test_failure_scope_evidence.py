"""Behavior qualification requires complete original receipts, not pass labels."""
from copy import deepcopy
import importlib
import json
from pathlib import Path
import unittest

evidence = importlib.import_module('surface.tests.resources.failure-scope.evidence')
replay = importlib.import_module('surface.tests.resources.stored-choice.lossless.replay_evidence')
ROOT = Path(__file__).resolve().parents[2]
REPORT = ROOT / 'docs/research/results/failure-scope-experiment.json'


class FailureScopeEvidence(unittest.TestCase):
    def test_actual_native_reference_and_source_receipts_qualify(self):
        evidence.validate(json.loads(REPORT.read_text()))

    def test_archive_views_reconstruct_without_repeating_declaration_payloads(self):
        data = json.loads(REPORT.read_text())
        commands = evidence.receipts(data)
        self.assertEqual(len(commands), 691)
        references = [c for c in data['commands'] if 'stdout_receipt' in c]
        self.assertEqual(len(references), 100)
        for row in references:
            self.assertEqual(commands[row['label']]['stdout'], commands[row['stdout_receipt']]['stdout'])

    def test_missing_runs_wrong_policy_invalid_errors_leaks_and_false_admission_fail(self):
        for defect in ('missing', 'policy', 'invalid-error', 'events', 'leak', 'timeout',
                       'public', 'pin', 'retained-owner'):
            data = deepcopy(json.loads(REPORT.read_text()))
            native = next(c for c in data['commands']
                          if c['label'] == 'explicit-preservation-inline-original-O2-run')
            bad = next(c for c in data['commands'] if c['label'].endswith('-bad-error-reference'))
            if defect == 'missing':
                data['runs'].pop()
            elif defect in ('policy', 'events'):
                lines = native['stdout'].splitlines()
                index = next(i for i, line in enumerate(lines) if 'primary:2' in line and ':refused' in line)
                fields = lines[index].split()
                if defect == 'policy':
                    fields[2] = '4'
                else:
                    events = fields[-1].split(',')
                    fields[-1] = ','.join(events + [events[-1]])
                lines[index] = ' '.join(fields)
                native['stdout'] = '\n'.join(lines) + '\n'
            elif defect in ('invalid-error', 'leak'):
                lines = bad['stdout'].splitlines()
                fields = lines[0].split()
                if defect == 'invalid-error':
                    fields[:3] = ['1', '1', '0']
                else:
                    fields[4] = '8'
                lines[0] = ' '.join(fields)
                bad['stdout'] = '\n'.join(lines) + '\n'
            elif defect == 'timeout':
                bad['outcome'] = 'timeout'
            elif defect == 'public':
                data['public_admission'] = True
            elif defect == 'pin':
                data['core_tools_built_from'] = '0' * 40
            else:
                row = next(c for c in data['commands'] if c['label'] == 'retained/provider.vive-declarations')
                interface = json.loads(row['stdout'])
                next(p for p in interface['procedures'] if p['name'] == 'take_choice')['formals'][0]['err'] = False
                row['stdout'] = json.dumps(interface)
            with self.subTest(defect=defect), self.assertRaises((AssertionError, KeyError)):
                evidence.validate(data)

    def test_unmarked_manual_clients_preserve_original_receipts(self):
        runs = replay.materialize(json.loads(
            (ROOT / 'docs/research/results/failure-scope-unmarked-replay.json').read_text()))
        self.assertEqual(runs['native']['native_observations'], 279)
        self.assertEqual(runs['reference']['reference_observations'], 93)


if __name__ == '__main__':
    unittest.main()
