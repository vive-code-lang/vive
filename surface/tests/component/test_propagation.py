"""A successful stored error has a tag even when its numeric payload is zero."""
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check
from surface.tools.native_frontend import request

PROGRAM = Path(__file__).parents[1] / "propagation/program.vive"


class ResultPropagation(unittest.TestCase):
    def test_stored_error_and_refusal_follow_operand_order(self):
        def observe(entry):
            return request("run", path=str(PROGRAM), entry=entry, inputs=[False, 1, 0])["observation"]

        self.assertEqual(observe("error_first"), {"status": "ok", "result": {"tag": "Err", "payload": [0]}})
        self.assertEqual(observe("trap_first"), {"status": "err", "result": None})
        self.assertEqual(observe("recovered"), {"status": "ok", "result": {"tag": "Ok", "payload": [10]}})

    def test_equal_tags_keep_distinct_nominal_types(self):
        source = """import std.result (Result)
variant Other = Ok value:word | Err error:word derive copy forget
pub fn bad(x:Result<word,word>):Other => x
"""
        with self.assertRaisesRegex(Diagnostic, "expected Other, found Result"):
            check(source)


if __name__ == "__main__":
    unittest.main()
