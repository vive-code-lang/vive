"""A word query can end while the result still borrows a map entry."""
from pathlib import Path
import unittest

from surface.tests.fixtures.word_resources import check_source, word_histories

PACKET = Path(__file__).resolve().parents[1] / "resources/scalar-reference-residents"


class ScalarReferenceResidents(unittest.TestCase):
    def test_queries_across_insertion_and_refusal(self):
        word_histories(self, PACKET / "lookup.vive", PACKET)

    def test_key_reference_must_close_before_its_home(self):
        def control(name):
            # Preserve the paired Core bodies. Their first line used an unquoted path.
            _, body = (PACKET / name).read_text().split("\n", 1)
            return check_source("import std.map (Map as HashMap, get as map_get)\n" + body)

        good = control("Core-control-fixed.vive")
        self.assertEqual(good.returncode, 0, good.stderr)
        early = control("Core-early-key-home-fixed.vive")
        self.assertNotEqual(early.returncode, 0)
        self.assertIn("'key_home' has a live read span or reference", early.stderr)
        self.assertIn("Finish using 'query'", early.stderr)

    def test_result_borrows_map_and_key_matches_its_element_type(self):
        for key, parent, message in [
            ("word", "key", "must derive from 'key'"),
            ("u8", "table", "matches both 'word' and 'u8'"),
        ]:
            with self.subTest(key=key, parent=parent):
                result = check_source(f"""import std.map as h
pub fn wrong(key:&{key}, table:&h.Map<word,word>) -> item:&word@{parent}
  return h.get(table, key)?
""")
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(message, result.stderr)
