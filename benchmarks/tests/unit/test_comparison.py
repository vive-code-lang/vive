from pathlib import Path
import unittest

from benchmarks.comparison import compare
from benchmarks.measure import summarize
from benchmarks.paired import pair


def cohort(times):
    samples = [{"ns": {"after": ns, "cpp": 100}} for ns in times]
    row = {"unit": "byte", "units_per_call": 64, **summarize(samples, ["after", "cpp"], 1, 64)}
    return {"results": {"scan": row}}


class CrossCohortRatios(unittest.TestCase):
    def test_mismatched_input_shapes_do_not_produce_a_paired_export(self):
        row = dict(name="cmp", kernel="compare", shape="early", unit="byte", units_per_call=64)
        with self.assertRaisesRegex(ValueError, "cmp"):
            pair(Path("before"), Path("after"), {"cases": [row]},
                 {"cases": [{**row, "shape": "late"}]})

    def test_opposite_machine_effects_remain_visible(self):
        slow = cohort([128, 127, 135, 124, 121, 130, 127, 125])
        fast = cohort([70, 75, 73, 71, 69, 72, 68, 77])
        row, = compare([slow, fast], "cpp", minimum_effect=0.05)
        self.assertEqual(row["status"], "mixed")
        short = cohort([70, 75, 73])
        row, = compare([slow, short], "cpp", minimum_effect=0.05)
        self.assertEqual(row["status"], "unresolved")
