"""Compare borrowed vector searches with the original custody and result tapes."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request


ROOT = Path(__file__).resolve().parents[3]
PACKET = ROOT / "surface/tests/iteration/readonly-count-helpers"
SOURCE = (PACKET / "current.vive").read_text()
TAPE = json.loads((PACKET / "CASES.json").read_text())


def while_client():
    return SOURCE.replace("  for i in ..limit", "  i := 0\n  while i < limit").replace(
        "  return Search.Missing()", "    i += 1\n  return Search.Missing()")


class CountResourceViews(unittest.TestCase):
    def test_prefix_reads_release_the_borrow_before_mutation(self):
        rows = TAPE["cases"]
        inputs = "".join(" ".join(map(str, [*r["inputs"], r["deny_allocation"]])) + "\n" for r in rows)
        for name, source in (("count", SOURCE), ("while", while_client())):
            with self.subTest(loop=name), TemporaryDirectory() as directory:
                out = Path(directory)
                file = out / "search.vive"
                file.write_text(source)
                for row in rows:
                    with self.subTest(case=row["id"]):
                        result = request("run", path=str(file), entry="run", inputs=encode(row["inputs"]))
                        tag, *payload = row["expected"]["words"]
                        expected = {"tag": ["Hit", "Absent", "ReadFailed"][tag],
                                    "payload": payload if tag == 0 else payload[:2]}
                        self.assertEqual(result["observation"], {"status": "ok", "result": expected})
                with (out / "unit.c").open("w") as unit:
                    subprocess.run([ROOT / "core/.lake/build/bin/nativeC", "export", file,
                                    "observe", TAPE["native_symbol"]], stdout=unit, check=True,
                                   env=dict(os.environ, VIVE_LIBRARY_ROOT=str(ROOT)))
                caller = out / "caller"
                subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-I", out, "-I", ROOT / "core/runtime",
                                ROOT / TAPE["observer"], "-o", caller], check=True)
                stdout = subprocess.check_output([caller], input=inputs, text=True)
                self.assertEqual([json.loads(line) for line in stdout.splitlines()],
                                 [row["expected"] for row in rows])

    def test_loan_cannot_be_used_to_mutate_or_move_the_owner(self):
        for call, why in (("vector_push(edit vec, 1)?", "ref<buffer"), ("drop vec", "borrowed")):
            source = SOURCE.replace("    match try vector_read_word", "    " + call + "\n    match try vector_read_word")
            with self.subTest(call=call), self.assertRaisesRegex(Diagnostic, why):
                request("inspect", path=str(PACKET / "current.vive"), source=source)

    def test_nested_reads_keep_the_same_owner(self):
        lines = ["fn read0(vec:&Vector<word>, i:word):word => vector_read_word(vec, i)?"]
        for depth in range(1, 12):
            lines.append(f"fn read{depth}(vec:&Vector<word>, i:word):word => read{depth - 1}(vec, i)?")
        source = SOURCE.replace("match try vector_read_word", "match try read11") + "\n".join(lines)
        result = request("run", path=str(PACKET / "current.vive"), source=source,
                         entry="run", inputs=[7, 11, "18446744073709551615", 11])
        self.assertEqual(result["observation"]["result"]["tag"], "Hit")
