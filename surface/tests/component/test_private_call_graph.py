"""Observe lexical input contracts across calls and both exits."""
from ctypes import c_uint64 as Word
import json
from pathlib import Path
import tempfile
import unittest

from core.tests.integration.scalar_cases import Probe, check_probes

ROOT = Path(__file__).resolve().parents[3]
EXAMPLES = ROOT / "core/spec/examples"


class PrivateCallGraph(unittest.TestCase):
    def test_refusal_retains_edits_through_forwarders(self):
        histories = ROOT / "surface/tests/inference/private-call-graph/CASES.json"
        rows = json.loads(histories.read_text())["cases"]
        probes = [
            Probe("ebml_width_" + name, [Word] * 4, Word,
                  [(*row["inputs"], int(row["expected"][field])) for row in rows])
            for name, field in [("status", "ok"), ("marker", "marker"), ("width", "width")]
        ]
        check_probes(EXAMPLES / "private-call-graph.vive", probes)

    def test_recursive_helpers_share_a_lexical_width(self):
        check_probes(EXAMPLES / "private-recursion.vive", [Probe("main", [], Word, [(5,)])])

    def test_named_group_member_skips_an_earlier_default(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = Path(tmp) / "bounded.vive"
            source.write_text("""signature Bounds(n:word)

fn within(value:word, floor:word=1, limit:word=255)
  guard floor <= value, value <= limit

pub fn probe(..arg:Bounds):word
  if !try within(arg.n, limit:arg.n)
    return 22
  return arg.n +% 1
""")
            check_probes(source, [Probe("probe", [Word], Word, [(0, 22), (301, 302)])])


if __name__ == "__main__":
    unittest.main()
