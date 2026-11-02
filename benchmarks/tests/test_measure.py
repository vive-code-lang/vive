from contextlib import nullcontext
import random
import unittest
from unittest.mock import patch

from benchmarks.catalog import Case
from benchmarks.measure import calibrate, median_interval, orders, sample, summarize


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

    def test_zero_pilot_grows_until_a_quantized_clock_advances(self):
        case = Case("scan", "slice", "tail", "item", 1, 2, 7)

        def run(arm, calls, seed):
            elapsed = calls * 200_000
            if arm == "after":
                elapsed = (elapsed // 1_000_000) * 1_000_000
            return elapsed, seed

        with patch("benchmarks.measure.time.perf_counter_ns", return_value=0):
            calls, pilot = calibrate(case, ["after", "cpp"], run, 1, 19)
        self.assertEqual(calls, 7)
        self.assertEqual(pilot["ns"], {"after": 1_000_000, "cpp": 1_400_000})

    def test_unmeasurable_pilot_stops_at_the_case_limit(self):
        case = Case("empty", "slice", "empty", "query", 1, 2, 4)
        with patch("benchmarks.measure.time.perf_counter_ns", return_value=0), self.assertRaisesRegex(ValueError, "after 4 calls"):
            calibrate(case, ["after"], lambda arm, calls, seed: (0, seed), 1, 19)

    def test_ratios_pair_observations_from_the_same_block(self):
        rows = [{"ns": {"after": a, "cpp": b}} for a, b in [(10, 10), (100, 20), (110, 110)]]
        report = summarize(rows, ["after", "cpp"], calls=10, units=2)
        self.assertEqual(report["after_over"]["cpp"], {"median": 1, "interval95": None})
        self.assertEqual(report["ns_per_unit"]["after"], 5)

    def test_zero_measured_block_restarts_the_whole_pairing_at_one_batch_size(self):
        case = Case("query", "text", "early", "query", 1, 1, 64)
        initial_seeds = set()

        def run(arm, calls, seed):
            if calls == 1 and seed != 123:
                initial_seeds.add(seed)
                if len(initial_seeds) == 2 and arm == "before":
                    return 0, calls
            return calls * 1_000_000, calls

        product = {"arms": {"before": {}, "after": {}}}
        with patch("benchmarks.measure.sample_drivers", return_value=nullcontext(run)):
            result = sample(case, product, 4, 1.0, 123)
        self.assertEqual(result["pilot"]["zero_sample_retries"][0]["block"], 1)
        self.assertEqual(result["calls_per_sample"], 8)
        self.assertEqual([row["checksum"] for row in result["samples"]], [8] * 4)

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
