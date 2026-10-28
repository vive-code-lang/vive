"""Retained workflow observations must support the reported paired result."""
import importlib.util
import json
from pathlib import Path
import statistics
import unittest

ROOT = Path(__file__).resolve().parents[2]
path = ROOT / 'surface/authoring/declaration-query/retain.py'
spec = importlib.util.spec_from_file_location('query_record', path)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


class DeclarationWorkflowEvidence(unittest.TestCase):
    def test_complete_workflows_and_freshness(self):
        record = json.loads((ROOT / 'docs/spec/results/surface-declaration-workflow.json').read_text())
        r = module.expand(record)
        self.assertEqual(r['status'], 'passed')
        self.assertEqual(r['revision'], '044b8d1cf369d996bccd6274636361536b966218')
        self.assertEqual(len(r['warm']), 8)
        self.assertEqual(len(r['cold']), 2)
        ratios = []
        for index, pair in enumerate(r['warm']):
            self.assertEqual(pair['order'], ['compiled', 'interpreted'] if index % 2 else ['interpreted', 'compiled'])
            left, right = pair['interpreted'], pair['compiled']
            self.assertEqual(left['generated'], right['generated'])
            for workflow in (left, right, *r['cold']):
                self.assertEqual(len(workflow['commands']), 6)
                self.assertAlmostEqual(workflow['wall_seconds'], sum(c['wall_seconds'] for c in workflow['commands']))
            for a, b in zip(left['commands'], right['commands'], strict=True):
                self.assertEqual([a[k] for k in ('label', 'exit_code', 'stdout', 'stderr')],
                                 [b[k] for k in ('label', 'exit_code', 'stdout', 'stderr')])
                for row in (a, b):
                    self.assertEqual(row['exit_code'], 0)
                    self.assertEqual(len(row['stages']), 2)
                    self.assertTrue(all(s['exit_code'] == 0 for s in row['stages']))
            ratios.append(right['wall_seconds'] / left['wall_seconds'])
        self.assertEqual(r['summary']['warm_compiled_over_interpreted'], ratios)
        self.assertEqual(r['summary']['median_ratio'], statistics.median(ratios))
        self.assertEqual(r['summary']['range'], [min(ratios), max(ratios)])
        self.assertEqual(r['cold'][0]['generated'], r['cold'][1]['generated'])
        self.assertEqual(r['cold'][1]['cache']['executable_bytes'], 145340560)
        self.assertEqual(len(r['controls']), 12)
        for i in range(0, 12, 2):
            a, b = r['controls'][i:i+2]
            self.assertEqual([a[k] for k in ('stdout', 'stderr', 'exit_code')],
                             [b[k] for k in ('stdout', 'stderr', 'exit_code')])
            if a['label'].startswith('invalid'):
                self.assertEqual(a['exit_code'], 3)
                self.assertEqual(a['stdout'], '')
            else:
                names = {p['name'] for p in json.loads(a['stdout'])['procedures']}
                self.assertEqual(names, {'visible'} if a['label'].startswith('original-False') else {'visible', 'hidden'})
        self.assertEqual(record['failed_attempt']['status'], 'failed')
        self.assertEqual(record['failed_attempt']['warm'], [])
