"""Check indexed capture paths, including nested and partially initialized selections."""
import unittest

from surface.tests.component.test_host_captures import HERE, cases, observe, replay
from surface.tools.native_frontend import Diagnostic, request

INDEXED = HERE / "indexed"


class IndexedHostCaptures(unittest.TestCase):
    def test_values_and_refusals(self):
        replay(self, INDEXED, "source-accessors.vive")

    def test_index_from_earlier_capture_and_trailing_text_slice(self):
        host = cases(INDEXED)["behaviors"][0]["host"]
        host["mirrors"] = [{"value": n, "ready": False} for n in (3, 5, 7)]
        self.assertEqual(observe(INDEXED / "earlier-index.vive", [host, 0])["result"], 7)
        order = {"conditions": [{"fields": ["x", ""], "desc": True}]}
        self.assertEqual(observe(INDEXED / "trailing-slice.vive", [order, 0])["result"], 2)

    def test_each_record_index_has_its_own_bounds(self):
        for layers, value in [([], None), ([{"rows": []}], None),
                              ([{"rows": [{"value": 9, "ready": True}]}], 9)]:
            with self.subTest(layers=layers):
                reply = observe(INDEXED / "two-index.vive", [{"layers": layers}, 0])
                self.assertEqual(reply, {"status": "err" if value is None else "ok", "result": value})

    def test_schema_must_declare_a_borrowed_record_element(self):
        for schema, reason in [
            ("pub host Store rows:Row[]", "unsupported host field"),
            ("pub record Row value:word\npub host Store rows:Row[]", "unsupported host field"),
            ("pub host Row value:word\npub record Store rows:Row[]", "view binds a host record or slice"),
            ("pub host Store rows:word", "requires a checked slice"),
            ("pub host Store rows:str[]", "view binds a host record or slice"),
        ]:
            source = schema + "\npub fn run(s:Store):word\n  view a := s.rows[0]\n  return a.value\n"
            with self.subTest(schema=schema), self.assertRaisesRegex(Diagnostic, reason):
                request("inspect", path=str(INDEXED / "schema.vive"), source=source)
