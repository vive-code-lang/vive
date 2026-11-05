"""Validate retained real refusals separately from synthetic gate regressions."""
from copy import deepcopy
import gzip
from importlib import import_module
import json
from pathlib import Path
import unittest

e = import_module('surface.tests.host-ordering.algorithm.misuse_evidence')
ROOT = Path(__file__).resolve().parents[3]


class HostMisuseEvidence(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = json.loads(gzip.decompress((ROOT / 'docs/research/results/host-source-misuse/misuse.json.gz').read_bytes()))
        cls.contracts = e.contracts()

    def test_retained_real_refusal_and_reference_scopes(self):
        self.assertEqual(e.validate_report(self.data, *self.contracts), e.COUNTS)
        self.assertEqual(len(self.data['git_commands']), 208)
        self.assertFalse(self.data['source_runtime_execution'])
        self.assertFalse(self.data['native_execution'])
        self.assertEqual(self.data['direct_reference'][0]['words'], [])

    def test_success_or_wrong_refusal_cannot_replace_actual_binding_error(self):
        for edit in ('success', 'diagnostic', 'stdout'):
            data = deepcopy(self.data)
            row = next(r for r in data['commands'] if '-check-existing' in r['label'])
            if edit == 'success': row.update(returncode=0, stdout='{"status":"checked"}\n', stderr='')
            elif edit == 'diagnostic':
                error = e.decode(row['stderr']); error['diagnostic']['code'] = 'S_TYPE'; row['stderr'] = json.dumps(error)
            else: row['stdout'] = 'stale output'
            with self.subTest(edit=edit), self.assertRaises(ValueError): e.validate_report(data, *self.contracts)

    def test_changed_products_and_reclassified_direct_error_refuse(self):
        for edit in ('product', 'direct'):
            data = deepcopy(self.data)
            if edit == 'product':
                row = next(r for r in data['commands'] if '-check-existing' in r['label'])
                row['products_after']['product.keep'][0]['mode'] = '0777'
            else:
                row = next(r for r in data['commands'] if r['label'] == 'direct-reference')
                result = e.decode(row['stdout']); result[0]['fault'] = 'entry-domain-trap'
                row['stdout'] = json.dumps(result); data['direct_reference'] = result
            with self.subTest(edit=edit), self.assertRaises(ValueError): e.validate_report(data, *self.contracts)


if __name__ == '__main__': unittest.main()
