from pathlib import Path
import tempfile
import unittest

from benchmarks.studies.ffmpeg.scc.replay import marked_instructions


class SCCInstructionCounter(unittest.TestCase):
    def test_read_the_named_region_before_simulator_stop(self):
        with tempfile.TemporaryDirectory() as scratch:
            profile = Path(scratch) / "read.callgrind"
            profile.write_text("desc: Trigger: Program termination\nevents: Ir\n"
                               "summary: 18446744073709551612\ntotals: 20413040\n")
            marked = Path(str(profile) + ".1")
            marked.write_text("desc: Trigger: Client Request: SCC lifetime region\nevents: Ir\n"
                              "summary: 20414494\ntotals: 20414494\n")
            self.assertEqual(marked_instructions(profile), 20414494)
            marked.write_text(profile.read_text())
            with self.assertRaisesRegex(ValueError, "SCC lifetime region"):
                marked_instructions(profile)
