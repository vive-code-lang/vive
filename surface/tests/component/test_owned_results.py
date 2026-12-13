"""Ownership and nominal identity through products, variants and returning calls."""
import unittest

from core.tests.integration.reference_cases import Call, check_calls
from surface.tests.owned_wrapper_cases import CORE, SOURCE, cases
from surface.tools.native_frontend import Diagnostic, request


class OwnedWrappers(unittest.TestCase):
    def test_selected_results_and_refusals(self):
        check_calls(SOURCE, [Call(entry, tuple(row["inputs"]), row["expected"]["words"] or None)
                             for entry, row in cases()], CORE)

    def reject(self, message, *bodies):
        text = SOURCE.read_text()
        for body in bodies:
            with self.subTest(body=body), self.assertRaisesRegex(Diagnostic, message):
                request("check", path=SOURCE, source=text + "\n" + body + "\n")

    def test_a_buffer_cannot_be_copied_through_a_field_or_an_envelope(self):
        self.reject("does not permit copying",
                    "fn bad(take box:Bundle):Numbers => box.data",
                    "fn bad(take box:Bundle):Bundle\n  copied := box\n  drop box\n  return move copied",
                    "fn bad(take r:Receipt):Receipt\n  copied := r\n  drop r\n  return move copied")
        self.reject("cannot derive copy", "record Wrapper data:Numbers derive copy forget")
        self.reject("read-only", "fn bad(box:Bundle):Answer => consume(move box)?")

    def test_move_unpack_and_forward_consume_the_original(self):
        self.reject("not definitely live",
                    "fn bad(take data:Numbers):Bundle\n  box := Bundle(move data, 1, false)\n  drop data\n  return move box",
                    "fn bad(take box:Bundle):Answer\n  first := consume(move box)?\n  return consume(move box)?",
                    "fn bad(take box:Bundle)\n  unpack(box, data, n, ready)\n  unpack(box, extra, m, valid)\n  drop data, extra",
                    "fn bad(take r:Receipt):Answer\n  next := relay(move r, 0, 0)?\n  drop r\n  return settle(move next, 0, 0)?")

    def test_storing_and_returning_cannot_abandon_a_live_owner(self):
        self.reject("must be vacant",
                    "fn bad(take r:Receipt):Answer => Err(0)",
                    "fn bad(take a b:Receipt):Receipt\n  a = move b\n  return move a",
                    "fn bad(take a b:Bundle):Bundle\n  a = move b\n  return move a")

    def test_equal_layouts_preserve_nominal_identity(self):
        self.reject("expected Bundle, found Raw", "fn bad(take box:Raw):Answer => consume(move box)?")
        self.reject("expected Info, found Other",
                    "record Other stamp:Meta ready:bool derive copy forget\nfn bad(val info:Other):Extra => Extra(info, 1)")
        self.reject("expected Result<Bundle,Code>, found Result<Bundle,Other>",
                    "domain Other = 0\nfn bad(take r:Result<Bundle,Other>):Answer => settle(move r, 0, 0)?")

    def test_a_wildcard_requires_an_implicit_disposer(self):
        body = """fn ignore(take r:Result<Key,Code>):word
  match r
    Ok(_) => return 1
    Err(_) => return 0
"""
        self.reject("no implicit disposer", "resource Key n:word\n" + body)
        program = SOURCE.read_text() + "\ntype Key = Bundle\n" + body + """
pub fn discard_case():word
  pending := make(3, true, 0, 0)?
  return ignore(move pending)?
"""
        actual = request("run", path=SOURCE, source=program, entry="discard_case", inputs=[])
        self.assertEqual(actual["observation"], {"status": "ok", "result": 1})
