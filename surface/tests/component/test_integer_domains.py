"""Admission and execution of nominal integer endpoints in ordinary functions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from surface.tools.native_frontend import Diagnostic, request


def outcome(source, *inputs, entry="f", path="<source>"):
    row = request("run", path=path, source=source, entry=entry, inputs=inputs)["observation"]
    return row["status"], row["result"]


class IntegerDomains(unittest.TestCase):
    def test_one_integer_declares_a_singleton(self):
        source = "pub domain Missing = -1\npub fn f():Missing => -1\n"
        self.assertEqual(outcome(source), ("ok", -1))
        with self.assertRaisesRegex(Diagnostic, "outside"):
            outcome(source.replace("=> -1", "=> 0"))

    def test_invalid_numeric_headers_are_located_source_errors(self):
        for name, code in (("u8", "S_NAME"), ("g<u8:integer>", "S_TYPE"),
                           ("g<T:number>", "S_TYPE"), ("g<T:integer,T>", "S_TYPE")):
            source = f"pub fn f(x:u16):u8 => u8(x)\nfn {name}(x:u16):u8 => 5\n"
            with self.subTest(name=name):
                with self.assertRaises(Diagnostic) as refusal:
                    outcome(source, 7)
                self.assertEqual((refusal.exception.code, refusal.exception.token.line), (code, 2))

    def test_checked_conversion_uses_the_destination_range(self):
        for bounds in ("i16", "-32768..=32767"):
            source = f"""pub domain Offset = {bounds}
pub domain Size = word
pub fn f(n:Offset):Size => Size(n)
"""
            self.assertEqual(outcome(source, 32767), ("ok", 32767))
            self.assertEqual(outcome(source, -1), ("err", None))

    def test_equal_intervals_still_need_a_conversion(self):
        source = "pub domain Key = word\npub domain Index = u64\npub fn f(k:Key):Index => k\n"
        with self.assertRaisesRegex(Diagnostic, "Index"):
            outcome(source, 3)
        self.assertEqual(outcome(source.replace("=> k", "=> Index(k)"), 3), ("ok", 3))

    def test_restricted_domain_uses_the_exact_lower_limit(self):
        source = "pub domain Below = i64.min..0\npub fn f():Below => Below.min\n"
        self.assertEqual(outcome(source), ("ok", str(-(2**63))))
        invalid = source.replace("..0", "..=word.max")
        with self.assertRaisesRegex(Diagnostic, "exceeds i64") as caught:
            outcome(invalid)
        error = caught.exception
        self.assertEqual((error.code, error.token.line, error.token.column), ("S_TYPE", 1, 1))
        with self.assertRaisesRegex(Diagnostic, "exceeds i64"):
            request("api", path="bounds.vive", source=invalid)

    def test_exclusive_limit_is_normalized_before_storage_selection(self):
        source = "pub domain Last = word.max..18446744073709551616\npub fn f():Last => Last.max\n"
        self.assertEqual(outcome(source), ("ok", str(2**64 - 1)))
        with self.assertRaisesRegex(Diagnostic, "empty domain"):
            outcome(source.replace("word.max..18446744073709551616", "i64.min..i64.min"))

    def test_bounds_convert_to_the_destination_domain(self):
        source = "pub domain Delta = i16\npub fn f():Delta => Delta(i8.max) - Delta(i8.min)\n"
        self.assertEqual(outcome(source), ("ok", 255))
        with self.assertRaisesRegex(Diagnostic, "expected u8, found u16"):
            outcome("pub fn f():u8 => u16.max\n")

    def test_bound_supplies_an_unconstrained_comparison_domain(self):
        self.assertEqual(outcome("pub fn f():bool => word.max == 18446744073709551615\n"), ("ok", True))

    def test_forwarded_worker_reads_the_width_of_a_byte_length(self):
        source = """fn price<T:integer>(n:T) -> value:T fee:word
  return n,T.bit_width
pub fn f(p:word):word
  marker:bytes := "é"
  value fee := match p
    0 => price(u8(254) +% marker.len)
    1 => price(u8(254) +% "é".len)
    _ => price(u8(255) +% 1)
  return word(value) + fee
"""
        self.assertEqual(outcome(source, 0), ("ok", 320))
        self.assertEqual(outcome(source, 1), ("ok", 320))
        self.assertEqual(outcome(source, 2), ("ok", 8))

    def test_converted_literals_preserve_word_arithmetic(self):
        for peer in ("word(1)", "maskof(Bits,Low)"):
            source = f"codes Bits = Low=0\npub fn f():word => {peer} +% word(255)\n"
            self.assertEqual(outcome(source), ("ok", 256))
            with self.assertRaisesRegex(Diagnostic, "requires word"):
                outcome(source.replace("():word", "():u8"))

    def test_static_byte_properties_keep_word_width(self):
        source = """pub fn f() -> wide narrow stride bound:word
  static marker := "é"
  static n := marker.len
  static w := u8(254) +% marker.len
  static b := u8(254) +% u8(marker.len)
  static s := u8(255) +% b"A".stride
  return w, b, s, u8(254) +% n
"""
        self.assertEqual(outcome(source), ("ok", [256, 0, 256, 256]))

    def test_imported_bound_and_shadowing_record_path(self):
        with TemporaryDirectory() as folder:
            path = Path(folder)
            (path / "limits.vive").write_text("pub domain N = 0..=9\n")
            source = """import limits as p
record Value max:p.N derive copy forget
record Box N:Value derive copy forget
pub fn f(n:p.N):p.N
  top:p.N := p.N.max
  p := Box(Value(n))
  return top - p.N.max
"""
            self.assertEqual(outcome(source, 4, path=path / "client.vive"), ("ok", 5))

    def test_generic_bound_uses_each_callers_interval(self):
        source = """pub domain Small = 2..=7
pub domain Negative = -9..=-2
fn last<Word:integer>(x:Word):bool => x == Word.max
pub fn small(x:Small):bool => last(x)
pub fn negative(x:Negative):bool => last(x)
"""
        for entry, end in (("small", 7), ("negative", -2)):
            for x in (end - 1, end):
                self.assertEqual(outcome(source, x, entry=entry), ("ok", x == end))
