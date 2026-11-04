"""Frozen read observations must distinguish wrong contracts and tool failures."""
import unittest
from unittest.mock import patch

from value_contracts.check import CORPUS, HOLDOUT, canonical, compare, qualify
from value_contracts.model import execute


class ReadContracts(unittest.TestCase):
    def test_frozen_answers_and_all_semantic_mutations(self):
        report = qualify()
        self.assertEqual(report['status'], 'passed-model-only')
        self.assertEqual(len(report['controls']), 11)
        self.assertEqual(report['admitted'], 32)
        self.assertEqual(len(report['post_model_holdouts']['controls']), 2)
        self.assertEqual(report['post_model_holdouts']['admitted'], 5)

    def test_post_model_loan_captures_cell_before_relink(self):
        case = next(c for c in HOLDOUT['cases'] if c['id']=='VCREAD-017-captured-pointee-origin')
        for policy in CORPUS['policies']:
            with self.subTest(policy=policy):
                row = compare(case, policy, corpus=HOLDOUT)
                self.assertEqual(row['actual']['observations'], [['read-loan', 101]])
                self.assertEqual(row['actual']['state']['link'], 'cell-B')

    def test_bool_identity_is_not_an_integer(self):
        self.assertNotEqual(canonical([True]), canonical([1]))

    def test_tool_crash_does_not_become_a_semantic_counterexample(self):
        with patch('value_contracts.check.execute', side_effect=RuntimeError('broken model')):
            with self.assertRaisesRegex(RuntimeError, 'broken model'): qualify()

    def test_unknown_policy_mutation_or_instruction_is_a_tool_error(self):
        for policy, mutation, program in [
                ('unknown', None, []), ('place', 'unknown', []),
                ('place', None, [['bind'], ['call'], ['typo'], ['return']])]:
            with self.assertRaises(ValueError): execute(program, policy, CORPUS['initial'], mutation)

    def test_misplaced_writer_is_not_a_language_refusal(self):
        with self.assertRaisesRegex(ValueError, 'writer stage'):
            execute([['bind'], ['write', 'callback', 'word', 9], ['call'], ['return']],
                    'stable-shallow', CORPUS['initial'])

    def test_shallow_result_pointee_keeps_its_original_storage(self):
        case = next(c for c in CORPUS['cases'] if c['id']=='VCREAD-013-return-pointee-loan')
        for policy in CORPUS['policies']:
            with self.subTest(policy=policy):
                self.assertEqual(compare(case, policy)['actual']['observations'], [['read-loan', 101]])


if __name__ == '__main__': unittest.main()
