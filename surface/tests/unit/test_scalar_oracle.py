"""Literal answers anchor the independent scalar oracle."""
import unittest

from surface.tests.oracles import KNOWN, expected


class ScalarOracle(unittest.TestCase):
    def test_known_answers(self):
        for entry, inputs, answer in KNOWN:
            with self.subTest(entry=entry, inputs=inputs):
                self.assertEqual(expected(entry, inputs), answer)
