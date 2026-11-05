"""Bounded Rust-host receipts must preserve exact frozen values and raw calls."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

evidence = import_module('surface.tests.host-ordering.native_evidence')
ROOT = Path(__file__).resolve().parents[3]


class HostNativeEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.receipt = json.loads(gzip.decompress(
            (ROOT/'docs/research/results/host-ordering/native.json.gz').read_bytes()))

    def test_actual_Rust_host_receipt_is_complete(self):
        self.assertEqual(evidence.validate(self.receipt),
                         dict(exports=13, builds=26, observations=120, source=False, native=True))

    def test_missing_duplicate_failed_or_unlogged_calls_fail(self):
        for kind in ('missing', 'duplicate', 'failed', 'unlogged'):
            data = deepcopy(self.receipt)
            if kind == 'missing': data['commands'].pop()
            elif kind == 'duplicate': data['commands'].append(deepcopy(data['commands'][0]))
            elif kind == 'failed': data['commands'][-1]['returncode'] = 1
            else: data['commands'][-1]['stdout'] = None
            with self.subTest(kind=kind), self.assertRaises(ValueError): evidence.validate(data)

    def test_erased_false_payload_cannot_be_hidden_in_matching_raw_logs(self):
        data = deepcopy(self.receipt)
        row = next(r for r in data['observations'] if r['unit']=='first_desc7' and not r['actual']['ok'])
        row['actual']['words'] = []; row['expected']['words'] = []
        raw = next(c for c in data['commands'] if c['label']==row['unit']+'-'+row['mode']+'-'+row['case'])
        raw['stdout'] = json.dumps(row['actual'])
        with self.assertRaises(ValueError): evidence.validate(data)

    def test_allocation_or_mutation_observations_cannot_be_relabelled(self):
        for kind in ('allocation', 'mutation'):
            data = deepcopy(self.receipt); row = data['observations'][0]
            for field in ('actual', 'expected'):
                if kind == 'allocation': row[field]['allocations']['alloc'] = 1
                else: row[field]['unchanged_input'] = False
            raw = next(c for c in data['commands'] if c['label']==row['unit']+'-'+row['mode']+'-'+row['case'])
            raw['stdout'] = json.dumps(row['actual'])
            with self.subTest(kind=kind), self.assertRaises(ValueError): evidence.validate(data)

    def test_frozen_pin_changes_and_omissions_fail(self):
        for kind in ('missing', 'changed'):
            data = deepcopy(self.receipt)
            if kind == 'missing': data['freezes'].pop()
            else: data['freezes'][0]['revision'] = '0'*40
            with self.subTest(kind=kind), self.assertRaises(ValueError): evidence.validate(data)

    def test_changed_source_text_cannot_be_hidden_in_matching_snapshot_log(self):
        data = deepcopy(self.receipt); row = data['snapshots'][1]
        row['snapshot']['sources'][0][1] += '\n# changed source\n'
        raw = next(c for c in data['commands'] if c['label']==row['group']+'-snapshot')
        raw['stdout'] = json.dumps(row['snapshot'])
        with self.assertRaises(ValueError): evidence.validate(data)

    def test_wrong_prerequisite_paths_fail(self):
        for suffix in ('-admit', '-declarations', '-reference'):
            data = deepcopy(self.receipt)
            raw = next(c for c in data['core_controls']['commands'] if c['label']=='ordering'+suffix)
            raw['argv'][-1] = '$CORE_RUN_ROOT/unrelated-input.vive'
            with self.subTest(suffix=suffix), self.assertRaises(ValueError): evidence.validate(data)

    def test_scope_coverage_and_revisions_cannot_be_promoted(self):
        for key, value in (('source_execution', True), ('native_observations', 121),
                           ('source_revision', 'HEAD'), ('core_tools_built_from', 'main')):
            data = deepcopy(self.receipt); data[key] = value
            with self.subTest(key=key), self.assertRaises(ValueError): evidence.validate(data)

    def test_failed_first_Rust_build_never_qualifies(self):
        failed = json.loads(gzip.decompress(
            (ROOT/'docs/research/results/host-ordering/native-failed.json.gz').read_bytes()))
        self.assertEqual((failed['status'], failed['builds'], failed['native_observations']), ('failed', 0, 0))
        self.assertIn('E0308', failed['commands'][-1]['stderr'])
        with self.assertRaises(ValueError): evidence.validate(failed)


if __name__ == '__main__':
    unittest.main()
