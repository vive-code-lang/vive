from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from benchmarks.studies.core.channel_handoff.schedule import paired


class HandoffPairing(unittest.TestCase):
    def test_ratio_pairs_each_seed_before_summarizing(self):
        rows = []
        for block, (vive, reference) in enumerate(((10, 10), (20, 100))):
            for arm, elapsed in (("vive", vive), ("hand", reference)):
                rows.append(dict(cohort="provider", placement="one", block=block, seed=block, digest=block,
                                 implementation=arm, wall_ns=elapsed, process_cpu_ns=elapsed))
        result = paired(rows)[0]
        self.assertAlmostEqual(result["vive_over_reference"]["wall_ns"]["median"], 0.6)
        self.assertTrue(result["same_provider"])
