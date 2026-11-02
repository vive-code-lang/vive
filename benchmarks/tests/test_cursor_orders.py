import itertools
import runpy
import unittest
from collections import Counter
from pathlib import Path


class CursorOrderTest(unittest.TestCase):
    def test_schedules_balance_positions_and_predecessors(self):
        root = Path(__file__).resolve().parents[2]
        sampler = runpy.run_path(str(root / 'core/bench/btree-into/sample_clear.py'))
        for width, count in ((5, 2), (6, 1)):
            with self.subTest(width=width):
                arms = tuple(range(width))
                orders = sampler['balanced_orders'](arms)
                self.assertTrue(all(len(order) == width for order in orders))
                for column in zip(*orders):
                    self.assertEqual(Counter(column), Counter({arm: count for arm in arms}))
                adjacent = Counter(pair for order in orders for pair in zip(order, order[1:]))
                self.assertEqual(adjacent, Counter({pair: count for pair in itertools.permutations(arms, 2)}))
