"""Check copied lookup against the original native allocator and loan rules."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from surface.tests.collections.histories import check_histories

ROOT = Path(__file__).resolve().parents[3]
STDLIB = ROOT / 'surface/tests/stdlib'


class StandardDequeGet(unittest.TestCase):
    def test_only_an_edit_can_change_the_callers_deque(self):
        source = """import std.owned_deque as d
type Ring = d.Deque<word>
pub fn push(edit q:Ring)
  d.deque_push_back(edit q,7)?
pub fn run():word
  using q := d.deque_init<word>(1)?
  push(edit q)?
  return d.deque_len(&q)?
"""
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / 'push.vive'
            file.write_text(source)
            row = json.loads(subprocess.check_output([ROOT / 'vive', 'run', file, 'run']))
            self.assertEqual(row, {'status':'ok', 'result':1})
            readonly = source.replace('push(edit q', 'push(q')
            for body, reason in [
                (readonly, "'q' is read-only"),
                (readonly.replace('d.deque_push_back(edit q,7)?', 'k := 7\n  invoke d.deque_push_back q k ?'),
                 "input 'q' requires edit"),
            ]:
                file.write_text(body)
                run = subprocess.run([ROOT / 'vive', 'check', file], text=True, capture_output=True)
                self.assertEqual(run.returncode, 1, run)
                self.assertIn(reason, run.stderr)

    def test_lookup_matches_the_original_allocation_and_free_events(self):
        check_histories(STDLIB / 'deque/lookup.vive', 'run', STDLIB / 'deque-get')

    def test_a_borrowed_lookup_identifies_the_actual_ring(self):
        source = """import std.owned_deque as d
type Ring = d.Deque<word>
pub fn lend(left:&Ring, right:&Ring, index:word) -> item:&word@left
  return d.deque_get(left,index)?
"""
        with tempfile.TemporaryDirectory() as directory:
            file = Path(directory) / 'borrow.vive'
            file.write_text(source)
            subprocess.check_output([ROOT / 'vive', 'check', file])
            for old, new, reason in [('get(left', 'get(right', "must derive from 'left'"),
                                     ('@left', '', 'explicit origin')]:
                with self.subTest(reason=reason):
                    file.write_text(source.replace(old, new))
                    row = subprocess.run([ROOT / 'vive', 'check', file], capture_output=True, text=True)
                    self.assertEqual(row.returncode, 1, row)
                    self.assertIn(reason, row.stderr)


if __name__ == '__main__':
    unittest.main()
