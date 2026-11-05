"""Preimplementation refusals never become evidence of a working host frontend."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

receiver = import_module('surface.tests.host-ordering.check_source')
ROOT = Path(__file__).resolve().parents[3]


class HostSourceBaseline(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.receipt = json.loads(gzip.decompress(
            (ROOT/'docs/research/results/host-source-baseline/baseline.json.gz').read_bytes()))
        cls.plan = json.loads((ROOT/'surface/tests/host-ordering/source-plan.json').read_text())

    def test_actual_source_check_and_API_baseline_is_complete(self):
        self.assertEqual(receiver.validate_report(self.receipt, self.plan),
                         dict(cases=41, checked=2, rejected=39, commands=89,
                              provider_admissions=2, snapshots=4, Source_runtime=False, native=False))

    def test_baseline_cannot_claim_candidate_target_or_runtime_qualification(self):
        for key, value in (('candidate_execution','passed'), ('native_execution',True),
                           ('emission_qualification','passed'), ('metadata_authority_controls','passed')):
            data = deepcopy(self.receipt); data[key] = value
            with self.subTest(key=key), self.assertRaises(RuntimeError): receiver.validate_report(data, self.plan)

    def test_missing_crashed_or_wrong_exit_commands_fail(self):
        for kind in ('missing', 'crashed', 'tool-error'):
            data = deepcopy(self.receipt)
            if kind=='missing': data['commands'].pop()
            elif kind=='crashed': data['commands'][0]['outcome'] = 'KeyboardInterrupt'
            else:
                next(c for c in data['commands'] if c['label']=='ordering-direct-check')['returncode'] = 3
            with self.subTest(kind=kind), self.assertRaises(RuntimeError): receiver.validate_report(data, self.plan)

    def test_guard_operations_and_core_revision_cannot_be_relabelled(self):
        for kind in ('git-version', 'wrong-diff-path', 'old-tools'):
            data = deepcopy(self.receipt)
            if kind=='git-version':
                row = data['git_commands'][3]; row['argv'] = ['git','version']; row['stdout'] = 'git version 2\n'
            elif kind=='wrong-diff-path': data['git_commands'][5]['argv'][-1] = 'surface/compiler'
            else: data['core_tools_built_from'] = '9edab289de4765173b24b88de224c57af16dbf74'
            with self.subTest(kind=kind), self.assertRaises(RuntimeError): receiver.validate_report(data, self.plan)

    def test_matching_snapshot_summaries_cannot_replace_frozen_provider_text(self):
        data = deepcopy(self.receipt)
        provider = next(row for row in data['providers'] if row['id']=='controls')
        for phase in ('before', 'after'):
            provider[phase]['sources'][0][1] += '\n# altered source\n'
            command = next(c for c in data['commands'] if c['label']=='controls-snapshot-'+phase)
            command['stdout'] = json.dumps(provider[phase])
        with self.assertRaises(RuntimeError): receiver.validate_report(data, self.plan)

    def test_legacy_API_shape_cannot_change_with_matching_raw_reply(self):
        data = deepcopy(self.receipt)
        case = next(row for row in data['cases'] if row['id']=='existing-domain-named-host')
        case['api']['domains']['host'] = [0,8]
        command = next(c for c in data['commands'] if c['label']==case['id']+'-api')
        command['stdout'] = json.dumps(case['api'])
        with self.assertRaises(RuntimeError): receiver.validate_report(data, self.plan)

    def test_frozen_source_and_candidate_predictions_cannot_be_rewritten(self):
        for kind in ('source', 'candidate'):
            data = deepcopy(self.receipt)
            if kind=='source': data['cases'][0]['files']['source.vive'] += '\n// changed\n'
            else: data['cases'][0]['candidate']['status'] = 'rejected'
            with self.subTest(kind=kind), self.assertRaises(RuntimeError): receiver.validate_report(data, self.plan)


if __name__=='__main__':
    unittest.main()
