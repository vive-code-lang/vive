"""A private query returns copied payloads without keeping the owner live."""
from ctypes import c_uint64 as Word
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.scalar_cases import Probe, check_probes
from surface.tests.collections.histories import check_histories

INFERENCE = Path(__file__).resolve().parents[1] / 'inference'
SOURCE = INFERENCE / 'view-queries.vive'


class PrivateViewQueryResults(unittest.TestCase):
    def test_search_returns_the_first_match_and_releases_each_allocation(self):
        check_histories(SOURCE, 'search', INFERENCE / 'private-resource-view-results')

    def test_record_can_outlive_the_owner_it_describes(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        source = Path(work.name) / 'record.vive'
        source.write_text("""import std.vector as v
import std.option (Option)
record Summary capacity:word derive copy forget
type Items = v.Vector<word>
fn query(xs:Items):Summary
  total := 0
  for _ in ..2
    total = total + v.capacity(&xs)?
  return Summary(total)
fn wrap(xs:Items) => Option.Some<Summary>(query(xs)?)
fn report(cap:word):Option<Summary>
  using xs := v.init<word>(cap)?
  return wrap(xs)?
pub fn run(cap:word):word
  match report(cap)?
    Some(s) => return s.capacity
    None => return 0
""")
        check_probes(source, [Probe('run', [Word], Word, [(0, 0), (7, 14)])])


if __name__ == '__main__':
    unittest.main()
