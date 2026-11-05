"""The exact real validator APIs must admit every bound receipt before counting."""
from importlib import import_module
import unittest

e = import_module('surface.tests.projection-catalog.accounting.account')
BINDING = '16b62331e92af28161db4fa813f453580173c609:surface/tests/projection-catalog/accounting/qualification-binding.json'


class RetainedProjectionBinding(unittest.TestCase):
    def test_all_three_real_validator_interfaces_accept_exact_bound_receipts(self):
        result = e.qualify(BINDING)
        self.assertEqual(tuple(result['gates']), ('runtime13', 'tools2', 'joint23'))
        self.assertEqual(result['gates']['runtime13']['native'], 104)
        self.assertEqual(result['gates']['tools2']['builds'], 0)
        self.assertEqual(result['gates']['joint23']['native'], 230)
        self.assertEqual(result['gates']['joint23']['cost'], 'not-run')


if __name__ == '__main__':
    unittest.main()
