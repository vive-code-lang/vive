"""Shared helpers preserve the distinct source locations of repeated calls."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tools.native_frontend import request

ROOT = Path(__file__).resolve().parents[3]
FIXTURE = ROOT / "surface/tests/build/call-planning/source.vive"


class CallPlanDiagnostics(unittest.TestCase):
    def test_shared_calls_map_to_the_two_authored_operands(self):
        lines = FIXTURE.read_text().splitlines()
        row = next(line for line in lines if line.startswith("fn d8("))
        columns = [row.index("d7(") + 1, row.rindex("d7(") + 1]
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory) / "unit.vive"
            source_map = Path(directory) / "unit.map.json"
            subprocess.run([ROOT / "surface/vive", "emit-core-export", FIXTURE, "--entry", "deep8",
                            "--output", output, "--map", source_map], check=True)
            unit = output.read_text().splitlines()
            mapped = json.loads(source_map.read_text())
            calls = [r for r in mapped["mappings"] if unit[r["core_line"] - 1].strip().startswith("call d7 ")]
            self.assertEqual([(r["source"], r["line"], r["column"]) for r in calls],
                             [(str(FIXTURE), lines.index(row) + 1, col) for col in columns])
            run = request("run", path=output, entry=mapped["core_entry"], inputs=[0])
            self.assertEqual(run["observation"], {"status": "ok", "result": 256})


if __name__ == "__main__":
    unittest.main()
