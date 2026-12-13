"""Both exits consume the selected vector and preserve the other owner's metadata."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.owned_wrapper_cases import CORE, SOURCE, products


NESTED = """import std.owned_vector (Vector)
domain Count = -9..=9
domain Other = -9..=9
record Pair z:Count a:bool derive copy forget
record Meta pair:Pair tail:Other derive copy forget
record Bundle data:Vector<word> snapshot:Meta last:Count
fn finish(take box:Bundle):Count
  unpack(box, data, stamp, last)
  using data
  return last
"""


class OwnedProducts(unittest.TestCase):
    def test_repack_and_each_terminal_exit(self):
        check_calls(SOURCE, [Call(entry, tuple(row["inputs"]), row["expected"]["words"][0])
                             for entry, row in products()], CORE)

    def test_scores_distinguish_terminal_status_and_field_order(self):
        text = SOURCE.read_text()
        probes = list(products())
        terminal = "  conditional_finish(move data)?"
        ignored = "  invoke conditional_finish(data) either"
        swapped = (text.replace("first, n, 3", "first, 3, n")
                       .replace("first, 2, 3", "first, 3, 2")
                       .replace("second, 5, 8", "second, 8, 5"))
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "changed.vive"
            for source, rows, scores in [
                (swapped, probes, (65, 72, 1217, 217, 1117, 117)),
                (text.replace(terminal, ignored), probes[2:], (1181,) * 4),
                (text.replace(terminal, ignored + "\n  fail"), probes[2:], (81,) * 4),
            ]:
                path.write_text(source)
                check_calls(path, [Call(entry, tuple(row["inputs"]), score)
                                   for (entry, row), score in zip(rows, scores, strict=True)], CORE)

    def test_signed_nested_metadata_keeps_field_order_and_domain_identity(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "signed.vive"
            path.write_text(NESTED)
            report = json.loads(subprocess.check_output(
                [CORE / ".lake/build/bin/declarations", "--within", path], cwd=CORE))

        def fields(name):
            return next(row["fields"] for row in report["nominals"] if row["name"] == name)

        data, snapshot, last = fields("Bundle")
        pair, tail = fields(snapshot["ty"]["name"])
        count, flag = fields(pair["ty"]["name"])
        self.assertEqual(data["ty"]["kind"], "buffer")
        self.assertEqual([count["name"], flag["name"]], ["z", "a"])
        self.assertEqual(count["ty"], last["ty"])
        self.assertEqual([count["ty"]["bounds"], tail["ty"]["bounds"]], [[-9, 9], [-9, 9]])
        self.assertNotEqual(count["ty"]["name"], tail["ty"]["name"])
        owner = next(p for p in report["procedures"] if p["name"] == "finish")["formals"][0]
        self.assertEqual((owner["entry"], owner["ok"], owner["err"]), (True, False, False))


if __name__ == "__main__":
    unittest.main()
