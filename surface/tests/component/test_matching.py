"""Exhaustive matching, lexical payloads and the public scalar frame."""
import unittest

from surface.tests.native import Diagnostic, check
from surface.tools.native_frontend import request


PREFIX = """module t
import std.result (Result)
domain N = 0..10
domain E = 20..21
"""
HELPER = "fn g(n:N):Result<N,E> => Ok(n)\n"
OK, ERR = "Ok(v) => return v", "Err(e) => return 0"


def entry(*arms, selector="g(n)?", after=""):
    rows = "".join(f"    {arm}\n" for arm in arms)
    return f"pub fn f(n:N):N\n  match {selector}\n{rows}{after}"


class MatchingContracts(unittest.TestCase):
    def rejected(self, body, reason):
        with self.assertRaisesRegex(Diagnostic, reason) as caught:
            check(PREFIX + HELPER + body)
        return caught.exception.token

    def test_exhaustive_and_unique_arms(self):
        self.rejected(entry(ERR), "missing Result arm 'Ok'")
        self.rejected(entry(OK, OK, ERR), "duplicate Result arm 'Ok'")
        for arms in [("_ => return 0",), ("Some(v) => return v", ERR)]:
            self.rejected(entry(*arms), "unknown Result alternative")

    def test_payload_contracts_and_scope(self):
        self.rejected(entry(OK, "Err(e) => return e"), "expects N")
        self.rejected(entry("Ok(v) => q := v", "Err(e) => q := 0", after="  return v\n"), "unknown place 'v'")
        self.rejected(entry(OK, "Err(e) => return v"), "unknown place 'v'")
        self.rejected(entry("Ok(_) => return _", ERR), "unknown place '_'")
        self.rejected(entry("Ok(v) =>\n      w := v\n      w := v\n      return w", ERR), "duplicate local 'w'")
        check(PREFIX + HELPER + entry("Ok(n) => return n", "Err(n) => return 0"))

    def test_direct_result_call_and_arguments(self):
        arms = ("Ok(n) => return n", "Err(n) => return 0")
        for selector, reason in [("word(n)", "unknown procedure 'Ok'"), ("n + 1", "unknown procedure 'Ok'"),
                                 ("missing(n)?", "unknown procedure 'missing'"), ("g()?", "g expects 1"),
                                 ("g(true)?", "expects N"), ("g(11)?", "outside range")]:
            with self.subTest(selector=selector):
                self.rejected(entry(*arms, selector=selector), reason)
        self.rejected("fn scalar(n:N):word => word(n)\n" + entry(*arms, selector="scalar(n)?"), "unknown procedure 'Ok'")

    def test_termination_and_loop_context(self):
        self.rejected(entry(OK, "Err(_) => q := 0"), "not definitely live")
        for transfer in ("break", "continue"):
            self.rejected(entry("Ok(v) => " + transfer, ERR), "outside a loop")
        caller = check(PREFIX + HELPER + entry(OK, ERR, after="  return 0\n"))
        actual = request("run", **caller.fields, entry="f", inputs=[5])
        self.assertEqual(actual["observation"], {"status": "ok", "result": 5})

    def test_inference_and_public_api(self):
        prefix = PREFIX + "places n:N\n"
        helper = "fn g(n):Result<N,E> => Ok(n)\n"
        a = check(prefix + helper + entry(OK, ERR))
        b = check(prefix + entry(OK, ERR) + helper)
        direct = check(PREFIX + "pub fn f(n:N):N => n\n")
        self.assertEqual(a.api("f"), b.api("f"))
        self.assertEqual(a.api("f"), direct.api("f"))
        signatures = request("signature", **b.fields)["signatures"]
        g = next(s for s in signatures if s["name"] == "g")
        self.assertEqual(g["parameters"][0]["type"], "N")

    def test_match_location(self):
        for body, reason, at in [(entry(), "expected an indented block", (7, 3)),
                                 (entry(OK), "missing Result arm 'Err'", (7, 3)),
                                 (entry(OK, OK, ERR), "duplicate Result arm 'Ok'", (9, 5)),
                                 (entry("Some(v) => return v", ERR), "unknown Result alternative", (8, 5))]:
            token = self.rejected(body, reason)
            self.assertEqual((token.line, token.column), at)


if __name__ == "__main__":
    unittest.main()
