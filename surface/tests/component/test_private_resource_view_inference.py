"""Typed read-only vector queries preserve their owner and its contents."""
from ctypes import c_uint64 as Word
from pathlib import Path
import subprocess
import tempfile
import unittest

from core.tests.integration.scalar_cases import Probe, check_probes
from surface.tests.collections.histories import check_histories

INFERENCE = Path(__file__).resolve().parents[1] / 'inference'
SOURCE = INFERENCE / 'view-queries.vive'
BIN = INFERENCE.parents[2] / 'core/.lake/build/bin'


class PrivateResourceViewInference(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.path = Path(work.name) / 'client.vive'

    def refuses(self, text, reason):
        self.path.write_text(text)
        result = subprocess.run([BIN / 'vive', 'check', self.path], text=True, capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn(reason, result.stderr)

    def test_peek_retains_elements_after_a_refused_growth(self):
        check_histories(SOURCE, 'read', INFERENCE / 'private-resource-views')

    def test_relay_returns_a_borrow_of_the_selected_owner(self):
        source = """import std.vector as v
pub type Items = v.Vector<word>
fn select(a b:&Items, n:word) => &b[n]
pub fn relay(left right:&Items, n:word) -> item:&word@right
  return select(left,right,n)?
pub fn test(value:word):word
  using left := v.init<word>(0)?
  using right := v.init<word>(1)?
  x := value
  v.push(edit right, move x)?
  item := relay(&left, &right, 0)?
  return item
"""
        self.path.write_text(source)
        check_probes(self.path, [Probe('test', [Word], Word, [(0, 0), (117, 117)])])
        self.refuses(source.replace('@right', '@left'), "must derive from 'left'")

    def test_callers_cannot_supply_a_type_mode_or_borrow_origin(self):
        size = 'fn size(xs:Items) => v.len(&xs)?'
        for helper, reason in (
            ('fn size(xs) => v.len(&xs)?', "missing type for 'xs'"),
            ('fn size(xs:v.Vector<u8>) => v.len(&xs)?', 'u8>'),
            ('fn size(xs:Items) => v.pop(edit xs)?', "'xs' is read-only"),
            ('fn size(xs:Items):word\n  v.drop(move xs)?\n  return 0', "'xs' is read-only"),
            ('fn size(xs:Items) => v.get(&xs, 0)?', "must be an incoming reference"),
        ):
            with self.subTest(helper=helper):
                self.refuses(SOURCE.read_text().replace(size, helper), reason)


if __name__ == '__main__':
    unittest.main()
