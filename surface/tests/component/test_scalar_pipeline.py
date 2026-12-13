"""Checked scalar declarations, lexical scopes and typed calls."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from surface.tools.core_declarations import select_declarations
from surface.tools.native_frontend import Diagnostic, request


HEADER = "module t\npub domain N = 0..=10\n"


def query(operation, source, **args):
    return request(operation, path="t.vive", source=HEADER + source, **args)


def run(source, *inputs):
    row = query("run", source, entry="f", inputs=inputs)["observation"]
    return row["status"], row["result"]


class SourceContracts(unittest.TestCase):
    def test_rejections(self):
        cases = [
            ("pub fn f(n:N):N => 11", "outside"),
            ("pub fn f(n:N):N\n  if n\n    return n\n  return n", "bool condition"),
            ("pub fn f(n:N):N => true", "expects N"),
            ("pub fn f(n:N):N\n  x := n\n  x := n\n  return x", "duplicate local"),
            ("pub fn f(n:N):N\n  break", "outside a loop"),
            ("pub fn f(n:N):N\n  if n == 0\n    return n", "not definitely live"),
            ("pub domain Other = 0..=10\npub fn f(n:N):Other => n", "expects Other"),
            ("domain Bad = 10..=0", "empty domain"),
            ("import std.no_such_module", "cannot load"),
            ("pub fn f(n:N):N\n  if n == 0\n    x := n\n  return x", "unknown"),
            ("pub fn f(n:N):N { return n }", "indent"),
            ("pub fn f(a b c:bool):bool => a == b == c", "grouping"),
            ("pub fn f(n:N):bool => n < n < n", "grouping"),
            ("pub fn f(n):N => n", "missing type"),
            ("fn f(n):N => 0", "missing type"),
            ("pub domain Other = 0..=10\nfn id(n:N) => n\npub fn f(n:Other):N => id(n)?",
             "expected N, found Other"),
        ]
        for source, reason in cases:
            with self.subTest(source=source), self.assertRaisesRegex(Diagnostic, reason):
                query("check", source)

    def test_missing_result_operand_points_to_the_name(self):
        with self.assertRaises(Diagnostic) as caught:
            query("check", "pub fn f(n:N):N\n  return missing")
        site = caught.exception.token
        self.assertEqual((caught.exception.code, site.line, site.column), ("S_NAME", 4, 10))

    def test_nested_shadows_restore_names_and_keep_writes_to_enclosing_slots(self):
        source = """fn widen(v:i8) => word(v)
pub fn f(a k:word):word
  result := a
  if k == 0
    a := a + 1
    if a < 10
      a := i8(a + 2)
      result = widen(a)?
    result += a
  else
    result += a
  return result + a
"""
        for a, k, value in [(1, 0, 7), (15, 0, 46), (1, 1, 3)]:
            self.assertEqual(run(source, a, k), ("ok", value))

    def test_prepared_call_resolves_nested_extrema(self):
        source = """fn pair(a b:word):word => a + b
pub fn f(n:word):word
  if try invoke pair(6, max(n 1), result) then return result
  fail
"""
        self.assertEqual(run(source, 0), ("ok", 7))
        self.assertEqual(run(source, 5), ("ok", 11))

    def test_domain_endpoints_and_explicit_conversions(self):
        self.assertEqual(run("pub domain Big = 0..=4294967296\npub fn f():Big => Big.max"),
                         ("ok", 4294967296))
        self.assertEqual(run("pub domain Signed = -1..=10\npub fn f():Signed => Signed.min"), ("ok", -1))
        self.assertEqual(run("pub fn f():N => N(true)"), ("ok", 1))
        source = "domain Other = 0..=10\npub fn f():N\n  x := 1\n  a := N(x)\n  b := Other(x)\n  return a"
        self.assertEqual(run(source), ("ok", 1))

    def test_arithmetic_checks_the_intermediate(self):
        self.assertEqual(run("pub fn f(n:N):N => n / 2", 9), ("ok", 4))
        for expression in ("(10 + 1) - 1", "0 + 4294967296", "1 / 0"):
            self.assertEqual(run("pub fn f():N => " + expression), ("err", None))

    def test_selected_contract_tracks_the_domain_and_ignores_unrelated_edits(self):
        source = HEADER + """pub domain Other = 0..=20
pub fn f(n:N):N => n
pub fn g(n:Other):Other => n
"""
        with TemporaryDirectory() as folder:
            path = Path(folder) / "t.vive"

            def selected(text):
                path.write_text(text)
                return select_declarations(request("provider-interface", path=path), ["f"])

            api = selected(source)
            f, = api["procedures"]
            self.assertEqual(f["name"], "f")
            self.assertEqual(f["formals"][0]["ty"], {"kind": "domain", "name": "N", "bounds": [0, 10]})
            self.assertEqual(api, selected(source.replace("0..=20", "0..=30")))
            self.assertEqual(api, selected(source.replace(":N => n", ":N => n + 0")))
            self.assertNotEqual(api, selected(source.replace("0..=10", "0..=9")))

    def test_transport_and_entry(self):
        source = "fn private(n:N):N => n\npub fn f(n:N):N => n"
        for entry, code in [("missing", "S_ENTRY"), ("private", "S_VISIBILITY")]:
            with self.subTest(entry=entry), self.assertRaisesRegex(Diagnostic, code):
                query("api", source, entry=entry)
        for args in [[], [-1], [True], [2**64]]:
            with self.subTest(inputs=args), self.assertRaisesRegex(Diagnostic, "S_INPUT"):
                run(source, *args)

    def test_parameter_default_and_inferred_result(self):
        for helper in ("fn id(n:N):N => n", "places n:N\nfn id(n) => n"):
            source = helper + "\npub fn f(n:N):N => id(n)?"
            self.assertEqual(run(source, 4), ("ok", 4))
        helper = "fn narrow(x:Other) => N(x)\n"
        entry = "pub fn f(n:Other):N => narrow(n)?\n"
        for order in (helper + entry, entry + helper):
            source = "pub domain Other = 0..=20\n" + order
            self.assertEqual(run(source, 5), ("ok", 5))
            self.assertEqual(run(source, 11), ("err", None))

    def test_unused_parameter_still_constrains_each_call(self):
        source = "fn ignore(x:bool):N => 0\npub fn f(n:bool):N => ignore(n)?"
        self.assertEqual(run(source, False), ("ok", 0))
        with self.assertRaisesRegex(Diagnostic, "expected bool, found N"):
            query("check", source + "\npub fn g(n:N):N => ignore(n)?")

    def test_long_alias_chain(self):
        bindings = "".join(f"  x{i} := x{i-1}\n" for i in range(1, 1400))
        self.assertEqual(run("pub fn f():N\n  x0:N := 0\n" + bindings + "  return x1399"), ("ok", 0))


if __name__ == "__main__":
    unittest.main()
