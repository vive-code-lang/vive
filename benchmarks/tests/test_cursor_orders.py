import itertools
import runpy
import unittest
from collections import Counter
from pathlib import Path


class CursorOrderTest(unittest.TestCase):
    def test_five_arm_schedule_balances_positions_and_predecessors(self):
        root = Path(__file__).resolve().parents[2]
        sampler = runpy.run_path(str(root / 'core/bench/btree-into/sample_clear.py'))
        arms = ('stock', 'single', 'field', 'rust', 'cpp')
        orders = sampler['balanced_orders'](arms)
        for column in zip(*orders):
            self.assertEqual(Counter(column), Counter({arm: 2 for arm in arms}))
        adjacent = Counter(pair for order in orders for pair in zip(order, order[1:]))
        self.assertEqual(adjacent, Counter({pair: 2 for pair in itertools.permutations(arms, 2)}))
