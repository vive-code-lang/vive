import unittest

from query_policy import MAX, backward, limit


class QueryPolicy(unittest.TestCase):
    def test_full_page_precedes_wrapped_offset(self):
        self.assertEqual(limit([1, 1, 0, MAX, 1]), 0)
        self.assertEqual(limit([1, 1, 0, MAX, 0]), 1)

    def test_backward_cursor_requires_known_state(self):
        self.assertEqual(backward([1, 0, 1, 0]), 3)
        self.assertIsNone(backward([1, 2, 1, 0]))
