"""Nominal integer widths, aliases and interval checks."""
import ctypes as c
import unittest

from caller import Caller, VIVE, WORD, observe


class Domains(Caller):
    def test_alias_keeps_the_declared_width_and_identity(self):
        (self.work / "units.vive").write_text("pub domain Code = u8\n")
        source = """import units as u (Code)
type Alias = Code
pub fn caller(x:Code) -> inv next width:word
  y:Alias := ~x
  z := x +% u.Code.from_bits(1)
  return y.bits, z.bits, Alias.bit_width
"""
        fn = self.export(source, [c.c_uint8])
        assert observe(fn, 0) == (255, 1, 8)
        assert observe(fn, 255) == (0, 0, 8)
        self.check_framed()
        self.source.write_text(source.replace("type Alias = Code", "domain Alias = u8"))
        self.assert_rejected([VIVE, "check", self.source], "Alias")

    def test_domain_endpoints_control_checked_conversion(self):
        fn = self.export("""domain Count = 0..20
domain Total = 0..=20
pub fn caller(x:word) -> value low high:word
  on fail return 99, 99, 99
  n := Count(x)
  return word(n), word(Count.max), word(Total.max)
""", [WORD])
        assert observe(fn, 19) == (19, 19, 20)
        assert observe(fn, 20) == (99, 99, 99)
        self.check_framed()

    def test_imported_conversions_preserve_identity_and_read_order(self):
        (self.work / "units.vive").write_text("pub domain Volume = 0..=1000\npub type Count = word\n")
        fn = self.export("""import units as u (Volume)
fn bump(edit n:word):word
  n += 1
  return n
pub fn caller(raw:word) -> quantity sum current:word
  on fail return 1001, 0, 0
  v := u.Volume(raw)
  second := Volume(raw)
  n := word(second)
  return word(v), u.Count(n) + bump(edit n), n
""", [WORD])
        assert observe(fn, 7) == (7, 15, 8)
        assert observe(fn, 1001) == (1001, 0, 0)
        self.check_framed()

        self.source.write_text("""import units as u
pub fn caller(raw:word):u.Volume
  v:u.Volume := raw
  return v
""")
        self.assert_rejected([VIVE, "check", self.source], "expects u.Volume", "Use .(raw)")

    def test_interval_does_not_imply_a_bit_width(self):
        for interval, expr in [("0..=word.max", "x +% 1"), ("0..=255", "x << k")]:
            self.source.write_text(f"""pub domain Rank = {interval}
pub fn caller(x:Rank, k:word):Rank => {expr}
""")
            self.assert_rejected([VIVE, "check", self.source], "bit width")

    def test_generic_checked_shift_needs_a_width(self):
        self.source.write_text("""pub domain Index = 0..=word.max
fn shift<T>(x:T) -> next:T
  int.shift_left next x 1 ?
  return
pub fn caller(i:Index):Index => shift(i)
""")
        self.assert_rejected([VIVE, "check", self.source], "bit width")


if __name__ == "__main__":
    unittest.main()
