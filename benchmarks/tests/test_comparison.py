import unittest

from benchmarks.comparison import compare
from benchmarks.measure import summarize


def cohort(times):
    samples = [{"ns": {"after": ns, "cpp": 100}} for ns in times]
    row = {"unit": "byte", "units_per_call": 64, **summarize(samples, ["after", "cpp"], 1, 64)}
    return {"results": {"scan": row}}


class CrossCohortRatios(unittest.TestCase):
    def test_opposite_machine_effects_remain_visible(self):
        slow = cohort([128, 127, 135, 124, 121, 130, 127, 125])
        fast = cohort([70, 75, 73, 71, 69, 72, 68, 77])
        row, = compare([slow, fast], "cpp", minimum_effect=0.05)
        self.assertEqual(row["status"], "mixed")
        short = cohort([70, 75, 73])
        row, = compare([slow, short], "cpp", minimum_effect=0.05)
        self.assertEqual(row["status"], "unresolved")
