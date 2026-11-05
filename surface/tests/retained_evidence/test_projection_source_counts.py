"""Pin independently recounted source data without loading a tokenizer."""
from importlib import import_module
from pathlib import Path
import unittest

e = import_module('surface.tests.projection-catalog.accounting.account')


class RetainedProjectionSourceCounts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        path = Path(__file__).resolve().parents[3] / 'docs/research/results/surface-projection-catalog/source-counts.json'
        cls.receipt = e.decode(path.read_bytes())

    def test_audited_counts_preserve_scope_and_unmet_target(self):
        r = self.receipt
        self.assertEqual(r['status'], 'passed-qualified-projection-source-counts')
        self.assertTrue(r['measurements_released'])
        expected = {'G': (157, 159), 'E': (166, 170), 'K': (251, 252),
                    'P': (489, 490), 'H': (447, 447)}
        for role, pair in expected.items():
            self.assertEqual(tuple(r['files'][role]['tokens'][encoding] for encoding in e.ENCODINGS), pair)
        self.assertEqual(r['totals']['complete_loaded']['G'], dict(cl100k_base=1093, o200k_base=1096))
        self.assertEqual(r['totals']['complete_loaded']['K'], dict(cl100k_base=1187, o200k_base=1189))
        self.assertFalse(any(row['meets_local_2x'] for scope in r['comparisons'].values()
                             for treatment in scope.values() for row in treatment.values()))
        self.assertEqual(r['whole_agent_gate'], 'open')
        self.assertEqual(r['observed_reuse'], 'unrun')

    def test_source_bytes_accountant_and_binding_match_immutable_git_objects(self):
        r = self.receipt
        files, origins = e.inputs()
        self.assertEqual(r['sources'], origins)
        for role, raw in files.items():
            self.assertEqual(len(raw), r['files'][role]['utf8_bytes'])
        self.assertEqual(r['source_revision'], '69e0ffde0e618b66bb7de8ca780a983abdc3e2a5')
        self.assertEqual(e.frozen_file(r['source_revision'], r['accountant']['path'])[0],
                         r['accountant']['git_blob'])
        binding = r['qualification']['binding']
        self.assertEqual(e.frozen_file(binding['revision'], binding['path'])[0], binding['git_blob'])
        self.assertEqual(tuple(r['qualification']['gates']), ('runtime13', 'tools2', 'joint23'))


if __name__ == '__main__':
    unittest.main()
