import unittest

from indexed_reopen_stock import execution_fetches, posting_pairs, sole_label_index


class IndexedReopenEvidence(unittest.TestCase):
    def test_fetch_counter_requires_an_explicit_successful_integer(self):
        scan = {'indexFetches': 0}
        explain = {
            'executionSuccess': True,
            'operationNode': [{'selectTopNode': {'selectNode': {'scanNode': scan}}}],
        }
        response = {'data': {'explain': explain}}
        self.assertEqual(execution_fetches(response), 0)
        scan['indexFetches'] = True
        self.assertIsNone(execution_fetches(response))
        scan['indexFetches'] = 1
        response['errors'] = [{'message': 'partial EXPLAIN response'}]
        self.assertIsNone(execution_fetches(response))
        del response['errors']
        explain['executionSuccess'] = False
        self.assertIsNone(execution_fetches(response))
        self.assertIsNone(execution_fetches({'data': None}))

    def test_index_identity_requires_a_single_index_on_label(self):
        go_index = {'Name': 'by_label', 'Fields': [{'Name': 'label'}]}
        rust_index = {'name': 'by_label', 'fields': [{'name': 'label'}]}
        self.assertTrue(sole_label_index([go_index], 'go'))
        self.assertTrue(sole_label_index([rust_index], 'rust'))
        self.assertFalse(sole_label_index([go_index, {'Name': 'by_seq'}], 'go'))
        self.assertFalse(sole_label_index([{'name': 'by_label', 'fields': [{'name': 'seq'}]}], 'rust'))

    def test_postings_preserve_multiplicity_and_check_index_identity(self):
        row = {'label': 'after', 'id': 'original'}
        self.assertEqual(posting_pairs({'index': 'by_label', 'active': [row, row]}),
                         [('after', 'original'), ('after', 'original')])
        with self.assertRaises(ValueError):
            posting_pairs({'index': 'by_seq', 'active': [row]})
