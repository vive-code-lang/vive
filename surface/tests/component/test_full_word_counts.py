"""Check wide count endpoints, early exits and writes before failure."""
import ctypes as c
import json
import unittest

from surface.tests.fixtures.counted import GROUP, workers
from surface.tools.json_wire import encode
from surface.tools.native_frontend import request


PACKET = GROUP / "full-word"
CLIENT = GROUP / "typed/high.vive"


class FullWordCounts(unittest.TestCase):
    def test_large_bounds_and_partial_edits(self):
        cases = json.loads((PACKET / "CASES.json").read_text())["normal"]
        with workers(CLIENT, cases) as native:
            for row in cases:
                with self.subTest(case=row["id"]):
                    success = row["expected"]["ok"]
                    value = row["expected"]["words"][0] if success else None
                    inputs = ["hex:" + bytes(row["bytes"]).hex(), *encode(row["inputs"])]
                    actual = request("run", path=str(CLIENT), entry=row["entry"], inputs=inputs)
                    self.assertEqual(actual["observation"], {
                        "status": "ok" if success else "err", "result": encode(value),
                        "mutableBytes": [row["final_bytes"]],
                    })
                    data = (c.c_ubyte * len(row["bytes"]))(*row["bytes"])
                    result = c.c_uint64(987654321)
                    ok = native[row["entry"]](data, c.c_size_t(len(data)), *map(c.c_uint64, row["inputs"]),
                                              c.byref(result))
                    self.assertEqual(ok, success)
                    self.assertEqual(result.value, value if success else 987654321)
                    self.assertEqual(list(data), row["final_bytes"])

    def test_latch_at_the_last_representable_word(self):
        source = (PACKET / "latch.vive").read_text().replace("proc latch", "pub proc latch")
        for row in json.loads((PACKET / "LATCH.json").read_text())["cases"]:
            with self.subTest(case=row["id"]):
                result = request("run", path="<source>", source=source, entry="latch", inputs=encode(row["inputs"]))
                self.assertEqual(result["observation"], {"status": "ok", "result": encode(row["expected"])})
