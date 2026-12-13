"""Short and indented arms take the same exits and respect payload scope."""
import json
from pathlib import Path
import unittest

from surface.tests.native import Diagnostic, check
from surface.tools.native_frontend import request

HERE = Path(__file__).resolve().parents[1] / "match-return-arms"
CANDIDATE = (HERE / "candidate.vive").read_text()


def replay(test, directory):
    rows = json.loads((directory / "CASES.json").read_text())["rows"]
    for name in ("control", "candidate"):
        for row in rows:
            with test.subTest(name=name, case=row["id"]):
                result = request("run", path=str(directory / (name + ".vive")),
                                 entry=row["entry"], inputs=row["inputs"])["observation"]
                expected = row["expected"]
                test.assertEqual(result, {"status": "ok", "result": expected["words"][0]}
                                 if expected["ok"] else {"status": "err", "result": None})


class MatchReturnArms(unittest.TestCase):
    def test_selected_returns_and_refusals(self):
        replay(self, HERE)

    def test_error_arm_cannot_read_success_payload(self):
        with self.assertRaises(Diagnostic):
            check(CANDIDATE.replace("if mode == 0 return Out(error)", "if mode == 0 return Out(value)"))

    def test_each_arm_is_checked(self):
        for arm, reason in [("", "missing"), ("    Ok(_) => fail\n    Ok(other) => return Out(other)", "duplicate")]:
            with self.subTest(arm=arm), self.assertRaisesRegex(Diagnostic, f"{reason} Result arm 'Ok'"):
                check(CANDIDATE.replace("    Ok(_) => fail", arm))
        with self.assertRaisesRegex(Diagnostic, "result expects Out"):
            check(CANDIDATE.replace("Out(value) + Out(mode)", "true"))
