"""Retained full-flow evidence must keep commands, literal outcomes and scope."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

mutation = import_module('surface.tests.libraries.word-spans.run_mutations')
ROOT = Path(__file__).resolve().parents[3]
RESULTS = ROOT/'docs/research/results/readonly-word-spans'


class WordSpanRuntimeEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.receipt = json.loads(gzip.decompress((RESULTS/'runtime.json.gz').read_bytes()))
        # Resolve fault anchors against the provider used by this receipt.
        path = (mutation.HERE / 'provider.vive').relative_to(ROOT)
        pinned = f'{mutation.runtime.BEHAVIOR_FREEZE}:{path.as_posix()}'
        files = Path(cls.enterClassContext(tempfile.TemporaryDirectory()))
        (files / path.name).write_bytes(subprocess.check_output(['git', 'show', pinned], cwd=ROOT))
        cls.enterClassContext(patch.object(mutation, 'HERE', files))

    def test_complete_runtime_receipt(self):
        self.assertEqual(mutation.validate_runtime(self.receipt),
                         dict(commands=1379, artifacts=92, reference=160, native=954))

    def test_missing_and_duplicate_commands_or_observations_fail(self):
        for field in ('commands', 'artifacts', 'reference', 'native'):
            for duplicate in (False, True):
                data = deepcopy(self.receipt)
                row = data[field].pop()
                if duplicate:
                    data[field] += [row, row]
                with self.subTest(field=field, duplicate=duplicate), self.assertRaises(RuntimeError):
                    mutation.validate_runtime(data)

    def test_missing_logs_are_distinct_from_empty_logs(self):
        for field in ('stdout', 'stderr', 'argv'):
            data = deepcopy(self.receipt)
            row = next(c for c in data['commands'] if c['label'].endswith('-O2-build'))
            row[field] = None
            with self.subTest(field=field), self.assertRaises(RuntimeError):
                mutation.validate_runtime(data)

    def test_failed_commands_cannot_keep_a_passing_headline(self):
        for update in ({'returncode':1}, {'outcome':'timeout'}):
            data = deepcopy(self.receipt)
            row = next(c for c in data['commands'] if c['label'].endswith('-reference-admit'))
            row.update(update)
            with self.subTest(update=update), self.assertRaises(RuntimeError):
                mutation.validate_runtime(data)

    def test_changed_native_error_field_cannot_recalibrate_oracle(self):
        data = deepcopy(self.receipt)
        row = next(r for r in data['native'] if r['case']=='error-seven')
        row['actual']['words'] = row['expected']['words'] = [0,0]
        label = '-'.join(row[k] for k in ('subject','mode','placement','case'))
        command = next(c for c in data['commands'] if c['label']==label)
        command['stdout'] = json.dumps(row['actual'])
        with self.assertRaises(RuntimeError):
            mutation.validate_runtime(data)

    def test_raw_command_and_summary_must_agree(self):
        data = deepcopy(self.receipt)
        command = next(c for c in data['commands'] if c['label'].endswith('-reference-declarations'))
        command['stdout'] = '{}'
        with self.assertRaises(RuntimeError):
            mutation.validate_runtime(data)

    def test_fault_source_anchor_cannot_be_replaced_by_matching_summaries(self):
        data = deepcopy(self.receipt)
        row = next(r for r in data['reference'] if r['subject']=='fault-direct-inline')
        site = next(s for s in row['fault_sites'] if s['source_procedure']=='fault_read')
        site['source_procedure'] = 'invented'
        command = next(c for c in data['commands'] if c['label']=='fault-direct-inline-reference')
        output = json.loads(command['stdout'])
        output['fault_sites'] = row['fault_sites']
        command['stdout'] = json.dumps(output)
        with self.assertRaises(RuntimeError):
            mutation.validate_runtime(data)

    def test_failed_partial_receipt_and_duplicate_json_fields_fail(self):
        failed = json.loads(gzip.decompress((RESULTS/'runtime-failed-02.json.gz').read_bytes()))
        with self.assertRaises(RuntimeError):
            mutation.validate_runtime(failed)
        with self.assertRaises(RuntimeError):
            mutation.decode('{"ok":true,"ok":false}')


if __name__ == '__main__':
    unittest.main()
