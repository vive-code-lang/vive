"""Check copied lookup against the original native allocator and loan rules."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[3]
STDLIB = ROOT / 'surface/tests/stdlib'
CORE = ROOT / 'core'


class StandardDequeGet(unittest.TestCase):
    def test_native_lookup_matches_the_original_allocation_and_free_events(self):
        data = json.loads((STDLIB / 'deque-get/CASES.json').read_text())
        cases = data['cases']
        with tempfile.TemporaryDirectory() as directory:
            work = Path(directory)
            code = subprocess.check_output([CORE / '.lake/build/bin/nativeC', 'export',
                                            STDLIB / 'deque/lookup.vive', 'run', 'vive_vector'])
            (work / 'unit.c').write_bytes(code)
            binary = work / 'lookup'
            subprocess.run([os.environ.get('CC', 'cc'), '-std=c11', '-O2', '-I', CORE / 'runtime',
                            '-I', work, ROOT / data['observer'], '-o', binary], check=True)
            records = [' '.join(map(str, [*c['inputs'], c['deny_allocation']])) for c in cases]
            rows = subprocess.check_output([binary], text=True, input='\n'.join(records) + '\n')
            for case, row in zip(cases, rows.splitlines(), strict=True):
                with self.subTest(history=case['id']):
                    self.assertEqual(json.loads(row), case['expected'])

    def test_a_borrowed_lookup_identifies_the_actual_ring(self):
        source = """import std.owned_deque as d
type Ring = d.Deque<word>
pub fn lend(edit left:&Ring, edit right:&Ring, index:word) -> item:&word@left
  return d.deque_get(edit left,index)?
"""
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / 'borrow.vive'
            file.write_text(source)
            subprocess.check_output([ROOT / 'vive', 'check', file])
            for old, new, reason in [('get(edit left', 'get(edit right', "must derive from 'left'"),
                                     ('@left', '', 'explicit origin')]:
                with self.subTest(reason=reason):
                    file.write_text(source.replace(old, new))
                    row = subprocess.run([ROOT / 'vive', 'check', file], capture_output=True, text=True)
                    self.assertEqual(row.returncode, 1, row)
                    self.assertIn(reason, row.stderr)


if __name__ == '__main__':
    unittest.main()
