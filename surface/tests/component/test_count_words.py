"""Exercise counted span reads, subwindows, traps and imported workers."""
import ctypes as c
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from surface.tools.json_wire import encode
from surface.tools.native_frontend import Diagnostic, request


ROOT = Path(__file__).resolve().parents[3]
GROUP = ROOT / "surface/tests/count-iteration"
CLIENT = GROUP / "typed/words.vive"
CASES = json.loads((GROUP / "words/CASES.json").read_text())["normal"]
Word = c.c_uint64


class CountWords(unittest.TestCase):
    def test_reference_and_native_keep_the_selected_span_and_output(self):
        names = sorted({row["entry"] for row in CASES})
        exports = [part for name in names for part in (name, "vive_" + name)]
        with TemporaryDirectory() as directory:
            out = Path(directory)
            subprocess.run([ROOT / "core/.lake/build/bin/nativeC", "export-many", CLIENT, out, *exports], check=True)
            library = out / "loops.so"
            subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-shared", "-fPIC",
                            "-I", ROOT / "core/runtime", *out.glob("*.c"), "-o", library], check=True)
            workers = c.CDLL(str(library))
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
                    worker = getattr(workers, "vive_" + row["entry"])
                    worker.restype = c.c_bool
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
