"""Reject incomplete timing treatments and summaries not derived from samples."""
import importlib.util
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location('provider_timing_evidence', ROOT / 'surface/bench/evidence.py')
evidence = importlib.util.module_from_spec(spec); spec.loader.exec_module(evidence)


def read():
    return json.loads((ROOT / 'docs/research/results/provider-query-object-timing.json').read_text())


class ProviderQueryTiming(unittest.TestCase):
    def test_complete_raw_samples(self):
        evidence.validate(read())

    def test_missing_work_or_fabricated_summary_fails(self):
        for defect in ('sample', 'stage', 'engine', 'summary', 'rss'):
            data = read()
            if defect == 'sample': data['samples'].pop()
            elif defect == 'stage':
                next(r for r in data['samples'] if r['id'].endswith('-pipeline'))['stages'].pop()
            elif defect == 'engine':
                row = data['treatments']['owners-compiled-query'][0]
                row[row.index('--core-query') + 1] = 'interpreted'
            elif defect == 'summary': data['summary']['words-compiled-query']['elapsed_ns'] = 1
            else: data['samples'][0]['max_stage_rss_kib'] = 1
            with self.subTest(defect=defect), self.assertRaises(AssertionError): evidence.validate(data)
