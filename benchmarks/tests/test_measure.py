import random
import unittest
from unittest.mock import patch

from benchmarks.catalog import Case
from benchmarks.measure import calibrate, median_interval, orders, summarize


class PairedSamples(unittest.TestCase):
    def test_short_marked_region_keeps_expensive_fixture_work_bounded(self):
        case = Case("clear", "table", "reserved", "entry", 32, 1)
        clock = 0

        def run(arm, calls, seed):
            nonlocal clock
            clock += calls * (4_000_000 if arm == "after" else 2_000_000)
            return 20 * calls, seed

        with patch("benchmarks.measure.time.perf_counter_ns", side_effect=lambda: clock):
            calls, pilot = calibrate(case, ["after", "cpp"], run, 1, 19)
        self.assertEqual(calls, 6)
        self.assertEqual(pilot["wall_ns"]["after"], 32_000_000)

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
