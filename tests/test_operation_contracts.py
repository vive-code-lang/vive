"""Independent traces distinguish backing, identity and responsible ownership."""
import unittest

from operation_contracts.check import CORPUS, qualify, replay
from operation_contracts.model import Operation


class OperationContracts(unittest.TestCase):
    def test_literal_corpus_and_all_policy_counterexamples(self):
        report = qualify()
        self.assertEqual(report['status'], 'passed-model-only')
        self.assertEqual(len(report['controls']), 10)

    def test_deadline_prefix_stays_unresolved_without_implicit_drain(self):
        history = next(h for h in CORPUS['histories'] if h['id']=='shutdown-unresolved-prefix')
        rows, mismatch = replay(history)
        self.assertIsNone(mismatch)
        state = rows[-1]['actual']['state']
        self.assertTrue(state['device_access'])
        self.assertTrue(state['target_due'])
        self.assertEqual(state['identity'], 'held')
        self.assertEqual(state['responsible'], 'caller')
        self.assertEqual(state['returns'], 0)

    def test_model_errors_do_not_count_as_behavioral_counterexamples(self):
        with self.assertRaisesRegex(ValueError, 'unknown mutation'): Operation(mutation='not-implemented')
        with self.assertRaisesRegex(ValueError, 'unknown event'): Operation().apply('not-implemented', {})


if __name__ == '__main__': unittest.main()
