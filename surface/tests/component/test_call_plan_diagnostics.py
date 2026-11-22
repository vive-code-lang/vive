"""The default strategy publishes a shared plan when full expansion is too large."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.native import export, load

ROOT = Path(__file__).resolve().parents[3]
FIXTURE = ROOT / 'surface/tests/build/call-planning/source.vive'


class CallPlanDiagnostics(unittest.TestCase):
    def test_cli_publishes_shared_code_and_locations_without_a_retry(self):
        expected, mapping = export(load(FIXTURE), 'deep8', calls='shared')
        with tempfile.TemporaryDirectory() as directory:
            for flags in ([], ['--calls', 'inline']):
                with self.subTest(flags=flags):
                    output = Path(directory) / 'unit.vive'
                    source_map = Path(directory) / 'unit.map.json'
                    result = subprocess.run([ROOT / 'surface/vive', 'emit-core-export',
                        FIXTURE, '--entry', 'deep8', '--output', output,
                        '--map', source_map, *flags], capture_output=True, text=True)
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(output.read_text(), expected)
                    self.assertEqual(json.loads(source_map.read_text())['mappings'], mapping)


if __name__ == '__main__':
    unittest.main()
