"""Two same-shaped cursor producers must agree on the nominal result."""
from pathlib import Path
import subprocess
import tempfile
import unittest

VIVE = Path(__file__).resolve().parents[3] / 'vive'
SOURCE = """import std.owned_deque as d
type Queue = d.Deque<word>
type Cursor = d.DequeIter<word>
opaque record Alternate anchored Queue front cap left:word

fn other(edit q:&Queue) -> it:Alternate@q
  return Alternate(0,0,0)

pub fn choose(edit q:&Queue, ranged:bool) -> it:Cursor@q
  if ranged
    return d.deque_range(edit q,0,0)?
  return d.deque_iter(edit q)?
"""


class AnchoredProviderCarriers(unittest.TestCase):
    def test_checked_producers_for_one_role_share_the_exact_carrier(self):
        with tempfile.TemporaryDirectory() as work:
            client = Path(work) / 'client.vive'
            client.write_text(SOURCE)
            subprocess.check_output([VIVE, 'check', client])
            client.write_text(SOURCE.replace('d.deque_iter(edit q)', 'other(edit q)'))
            run = subprocess.run([VIVE, 'check', client], capture_output=True, text=True)
            self.assertEqual(run.returncode, 1, run)
            self.assertIn('Alternate', run.stderr)
            self.assertIn('DequeIter<word>', run.stderr)
