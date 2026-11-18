"""Indexed raw spans preserve character positions, Unicode bytes and bounds."""
from pathlib import Path
import subprocess
import unittest

from benchmarks.build import lake_for

ROOT = Path(__file__).resolve().parents[3]


class IndexedDocument(unittest.TestCase):
    def test_manual_ASCII_Unicode_line_EOF_and_ordinal_cases(self):
        result = subprocess.run([lake_for(ROOT / 'core', None), '-d', ROOT / 'core',
            'env', 'lean', '--run', ROOT / 'surface/tests/documents/IndexedDocument.lean'],
            capture_output=True, text=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('indexed document scratch checks: passed', result.stdout)


if __name__ == '__main__':
    unittest.main()
