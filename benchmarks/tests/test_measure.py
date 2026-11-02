import random
import unittest

from benchmarks.measure import median_interval, orders, summarize


class PairedSamples(unittest.TestCase):
    def test_ratios_pair_observations_from_the_same_block(self):
        rows = [{"ns": {"after": a, "cpp": b}} for a, b in [(10, 10), (100, 20), (110, 110)]]
        report = summarize(rows, ["after", "cpp"], calls=10, units=2)
        self.assertEqual(report["after_over"]["cpp"], {"median": 1, "interval95": None})
        self.assertEqual(report["ns_per_unit"]["after"], 5)

    def test_order_statistic_interval_keeps_95_percent_coverage(self):
        self.assertIsNone(median_interval([1, 2, 3, 4, 5]))
        self.assertEqual(median_interval(list(range(16, 0, -1))), [4, 13])

    def test_every_arm_occupies_each_position_in_a_full_cycle(self):
        arms = ["before", "after", "cpp", "rust"]
        blocks = list(orders(arms, 10, random.Random(11)))
        for start in [0, 4]:
            for column in zip(*blocks[start:start + 4]):
                self.assertCountEqual(column, arms)
        self.assertEqual(len(blocks), 10)
