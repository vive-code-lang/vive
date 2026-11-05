"""Check fresh retained Source/Core outcomes after the scalar certificate repair."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[3]
core = import_module('surface.tests.host-ordering.algorithm.comparison_evidence')
source = import_module('surface.tests.host-ordering.algorithm.evidence')


class HostPostScalarEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.core = json.loads(gzip.decompress((ROOT / 'docs/research/results/host-core-comparison/runtime.json.gz').read_bytes()))
        cls.source = json.loads(gzip.decompress((ROOT / 'docs/research/results/host-post-scalar-source/main.json.gz').read_bytes()))
        cls.core_contracts, cls.source_contracts = core.contracts(), source.contracts()

    def test_both_real_cohorts_retain_separate_counts_and_matching_tools(self):
        self.assertEqual(core.validate_report(self.core, *self.core_contracts), core.COUNTS)
        checked = source.validate_report(self.source, *self.source_contracts)
        self.assertEqual(self.source['coverage'], source.COUNTS)
        self.assertEqual({k: checked[k] for k in ('Reference', 'native', 'styles')},
                         dict(Reference=72, native=144, styles=2))
        self.assertEqual(self.core['core_tools_built_from'], self.source['core_tools_built_from'])
        self.assertFalse(self.core['source_compilation'])
        self.assertEqual(len(self.core['cleanup']), 30)
        self.assertEqual(len(self.source['cleanup']), 4)

    def test_core_public_error_mask_and_native_tag_cannot_be_recalibrated(self):
        for edit in ('ABI', 'native'):
            data = deepcopy(self.core)
            if edit == 'ABI':
                row = next(r for r in data['commands'] if r['label'] == 'original-snapshot')
                snapshot = core.decode(row['stdout'])
                proc = next(p for p in snapshot['interface']['procedures'] if p['name'] == 'core_ordering')
                proc['formals'][-1]['err'] = True
                row['stdout'] = json.dumps(snapshot); data['artifacts'][0]['snapshot'] = snapshot
            else:
                row = next(r for r in data['commands'] if r['label'] == 'original-O0-empty-both')
                value = core.decode(row['stdout']); value['words'] = [0, 0]; row['stdout'] = json.dumps(value)
            with self.subTest(edit=edit), self.assertRaises(ValueError): core.validate_report(data, *self.core_contracts)

    def test_source_ineligibility_cannot_become_an_ordinary_error(self):
        data = deepcopy(self.source)
        row = next(r for r in data['commands'] if '-O0-empty-both' in r['label'])
        value = source.decode(row['stdout']); value['words'] = [0, 0]; row['stdout'] = json.dumps(value)
        with self.assertRaises(ValueError): source.validate_report(data, *self.source_contracts)


if __name__ == '__main__': unittest.main()
