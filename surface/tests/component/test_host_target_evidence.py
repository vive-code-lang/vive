"""Validate the retained real publication controls without rerunning their tools."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

runner = import_module('surface.tests.host-ordering.check_targets')
ROOT = Path(__file__).resolve().parents[3]
PLAN, SOURCE = [json.loads((runner.HERE/name).read_text()) for name in
                ('targets-plan.json', 'source-plan.json')]
REPORT = json.loads(gzip.decompress((ROOT/'docs/research/results/host-source-targets/targets.json.gz').read_bytes()))


class HostTargetEvidence(unittest.TestCase):
    def test_actual_eight_case_receipt_preserves_the_exact_scope(self):
        self.assertEqual(runner.validate_report(REPORT, PLAN, SOURCE),
                         dict(cases=8, commands=28, provider_admissions=1, snapshots=2,
                              source_checks=8, source_apis=8, target_refusals=8,
                              Source_runtime=False, native=False, backend_extension=False))
        self.assertEqual(REPORT['source_revision'], 'a026f6acec9fd25d8e5d8ab427bdd7b292d0ee60')
        self.assertEqual(len(REPORT['git_commands']), 131)

    def test_correlated_protected_mode_changes_cannot_replace_the_frozen_state(self):
        data = deepcopy(REPORT)
        actor = next(row for row in data['commands'] if row['label'] == 'emit-core-existing-refuse')
        for side in ('protected_before', 'protected_after'):
            next(row for row in actor[side]['case_tree'] if row['path'] == 'product.keep')['mode'] = '0777'
            actor[side]['products']['product.keep'][0]['mode'] = '0777'
        with self.assertRaises(ValueError): runner.validate_report(data, PLAN, SOURCE)

    def test_wrong_grouped_precedence_or_missing_observations_cannot_qualify(self):
        data = deepcopy(REPORT)
        summary = next(row for row in data['cases'] if row['id'] == 'grouped-absent')
        summary['refusal']['diagnostic']['code'] = 'S_EXPORT_GROUP'
        next(row for row in data['commands'] if row['label'] == 'grouped-absent-refuse')['stderr'] = json.dumps(summary['refusal'])
        with self.assertRaises(ValueError): runner.validate_report(data, PLAN, SOURCE)
        for field in ('cases', 'commands', 'git_commands'):
            data = deepcopy(REPORT); data[field].pop()
            with self.subTest(field=field), self.assertRaises(ValueError):
                runner.validate_report(data, PLAN, SOURCE)


if __name__ == '__main__':
    unittest.main()
