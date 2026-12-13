"""Exercise counted span reads, subwindows, traps and imported workers."""
import ctypes as c
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from surface.tests.fixtures.counted import GROUP, workers
from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request


CLIENT = GROUP / "typed/words.vive"
CASES = json.loads((GROUP / "words/CASES.json").read_text())["normal"]
Word = c.c_uint64


class CountWords(unittest.TestCase):
    def test_reference_and_native_keep_the_selected_span_and_output(self):
        with workers(CLIENT, CASES) as native:
            for row in CASES:
                with self.subTest(case=row["id"]):
                    start, stop = row["begin"], row["end"]
                    span = row["backing"][start:stop]
                    values = ["span:" + ",".join(map(str, span)), *encode(row["inputs"])]
                    result = request("run", path=str(CLIENT), entry=row["entry"], inputs=values)["observation"]
                    expected = row["expected"]
                    self.assertEqual(result["status"], expected["status"])
                    if expected["words"]:
                        self.assertEqual(result["result"], encode(expected["words"][0]))

                    data = (Word * len(row["backing"]))(*row["backing"])
                    output = Word(987654321)
                    worker = native[row["entry"]]
                    ok = worker(c.byref(data, start * c.sizeof(Word)), c.c_size_t(stop - start),
                                *map(Word, row["inputs"]), c.byref(output))
                    self.assertEqual(ok, expected["status"] == "ok")
                    self.assertEqual(output.value, expected["native_output"])
                    self.assertEqual(list(data), row["backing"])

    def test_import_visibility_and_body_edits_reach_the_window(self):
        with TemporaryDirectory() as directory:
            root = Path(directory)
            client = root / CLIENT.name
            client.write_text(CLIENT.read_text())
            worker = root / "word_counts.vive"
            source = (CLIENT.parent / worker.name).read_text()
            def run():
                return request("run", path=str(client), entry="window", inputs=["span:2,3,4", 1, 3, 2])
            worker.write_text(source)
            self.assertEqual(run()["observation"]["result"], 7)
            worker.write_text(source.replace("Value(input[i])", "Value(input[i]) + 1"))
            self.assertEqual(run()["observation"]["result"], 9)
            worker.write_text(source.replace("pub fn total", "fn total"))
            with self.assertRaisesRegex(Diagnostic, "total"):
                run()
            worker.write_text(source)
            self.assertEqual(run()["observation"]["result"], 7)
