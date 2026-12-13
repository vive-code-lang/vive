"""Native scalar evaluation, short circuits and match arms."""
import ctypes as c
import os
import unittest

from caller import BYTE, Caller, SOURCE, VIVE, WORD, observe


class NativeValues(Caller):
    def test_boolean_conditions(self):
        source = """fn identity<T>(value:T):T => value
fn check(edit count:word):bool
  count += 1
  return true
pub fn caller(x:i16, allowed:bool) -> visits value retryable:word
  count := 0
  ready := identity(x < 0)?
  selected := if ready then allowed else false
  a := if selected && check(edit count)? then 7 else 3
  b := if check(edit count)? ^ selected then 1 else 0
  return count, a, b
"""
        fn = self.export(source, [c.c_int16, c.c_bool])
        assert observe(fn, -3, True) == (2, 7, 0)
        assert observe(fn, -3, False) == (1, 3, 1)
        assert observe(fn, 1, True) == (1, 3, 1)
        self.check_framed()
        for body in ("guard n\n  return 0", "while n\n    break\n  return 0", "return !n",
                     "return if n then 7 else 3", "return false && n"):
            self.source.write_text(f"pub fn caller(n:i16):word\n  {body}\n")
            self.assert_rejected([VIVE, "check", self.source], "bool condition", "i16", "!= 0")

    def test_grouped_comparisons(self):
        source = """pub fn caller(x:word, selected:bool) -> left right both:word
  left = if (x < 3) == selected then 7 else 8
  right = if selected == (x in 1..3) then 4 else 5
  both = if 0 < x && x < 3 then 1 else 0
"""
        fn = self.export(source, [WORD, c.c_bool])
        assert observe(fn, 0, True) == (7, 5, 0)
        assert observe(fn, 2, False) == (8, 5, 1)
        for test in ("x < 3", "x in 1..3"):
            self.source.write_text(source.replace(f"({test})", test))
            self.assert_rejected([VIVE, "check", self.source], "comparison operators require explicit grouping")

    def test_inline_statement(self):
        source = """places: word
private fn accept(pos)
  guard pos != 1

fn caller(edit dst:mutbytes, enabled pos) -> value count status
  level = 0
  if enabled then level += 1
  else if pos then level = 2
  if enabled then dst[pos] = level
  if enabled then invoke accept pos else refused
  if enabled then guard pos < 2 else blocked
  count = if enabled then 3 else 0
  return level, count, 1
  refused:
  return level, 0, 2
  blocked:
  return level, 0, 3
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 3)(4, 5, 6)
        assert observe(fn, data, 3, 0, 99) == (2, 0, 1)
        assert list(data) == [4, 5, 6]
        assert observe(fn, data, 3, 1, 0) == (1, 3, 1)
        assert observe(fn, data, 3, 1, 1) == (1, 0, 2)
        assert observe(fn, data, 3, 1, 2) == (1, 0, 3)
        assert list(data) == [1, 1, 1]

    def test_inline_alternate(self):
        source = """places: word
private fn publish edit data:mutbytes, index
  data[index] = 26

fn caller edit data:mutbytes, take_first inner -> outer value seen
  tag level = 11 4
  if take_first
    if inner then tag := 19
    else level += 3
  else if inner then level = 5
  else invoke publish data 1 else short
  if level > 4 then data[0] = level
  else
    level = 8
    data[0] = tag
  return tag level 1
  short:
  return tag level 0
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 2)(3, 5)
        assert observe(fn, data, 1, 1, 1) == (11, 8, 1) and data[0] == 11
        assert observe(fn, data, 1, 1, 0) == (11, 7, 1) and data[0] == 7
        assert observe(fn, data, 1, 0, 1) == (11, 5, 1) and data[0] == 5
        assert observe(fn, data, 1, 0, 0) == (11, 4, 0) and list(data) == [5, 5]
        assert observe(fn, data, 2, 0, 0) == (11, 8, 1) and list(data) == [11, 26]

    def test_match_precedence(self):
        fn = self.export("""places: word
codes Event
  Read=1000 Write=1003 Last=1063 pattern=1042
end
fn caller(x, pattern) -> selected visits dynamic
  visits = 0
  match x as Event
    Read | Write => selected = 1
    Write | 1011 | Last => selected = 2
    pattern => selected = 3
    1008 => selected = 4
    1024 => selected = 5
    1032 => selected = 6
    _ => selected = 0
  match x
    1000 => dynamic = 1
    pattern =>
      visits +%= 1
      dynamic = 2
    1011 | 1012 | 1013 | 1014 | 1015 => dynamic = 3
    _ => dynamic = 0
""", [WORD, WORD])
        for value, selected in [(999, 0), (1000, 1), (1002, 0), (1003, 1),
                                (1042, 3), (1063, 2), (1064, 0), (1127, 0), (2**64 - 1, 0)]:
            assert observe(fn, value, value) == (selected, int(value != 1000), 1 if value == 1000 else 2)
        assert observe(fn, 1011, 99) == (2, 0, 3)

    def test_scalar_float_bits(self):
        fn = self.export("""places: word
fn caller(xb yb) -> sum difference input
  let x y result:f64
  fp.from_bits(x, xb)
  fp.from_bits(y, yb)
  static for (op, dst) in [(fp.add, sum), (fp.sub, difference)]
    op(result, x, y)
    dst = result.bits
  input = y.bits
""", [WORD, WORD])
        assert observe(fn, 0x4008000000000000, 0x3ff0000000000000) == (
            0x4010000000000000, 0x4000000000000000, 0x3ff0000000000000)

    def test_byte_match(self):
        fn = self.export("""places: word
private fn count(edit visits, n) -> value
  visits +%= 1
  return n
fn caller(name:bytes, n) -> visits category chosen
  visits = 0
  match count(edit visits, n)?
    2 | 5 | 6 => chosen = 1
    6 | 9 => chosen = 2
    _ => chosen = 0
  match name
    "small" | "x" =>
      visits +%= 1
      category = 11
    "x" | "other" => category = 12
    _ => category = 13
""", [c.c_void_p, c.c_size_t, WORD])
        for name, n, expected in [(b"x", 6, (2, 11, 1)), (b"small", 9, (2, 11, 2)),
                                   (b"other", 2, (1, 12, 1)), (b"", 7, (1, 13, 0))]:
            data = c.create_string_buffer(name)
            assert observe(fn, data, len(name), n) == expected

    def test_lazy_choices(self):
        fn = self.export("""places: word
private fn tick(edit calls, x) -> value
  calls +%= 1
  guard x != 7
  return x
fn caller(x) -> calls value accepted
  calls = 0
  value = 91
  on fail goto refused
  value = 10 +% (if x then (if x == 1 then tick(edit calls, 2)? else tick(edit calls, x)?) else 3)
  if (if x then x == 1 else true) return calls, value, 1
  return calls, value, 2
  refused:
  return calls, value, 0
""", [WORD])
        for x, expected in [(0, (0, 13, 1)), (1, (1, 12, 1)),
                            (3, (1, 13, 2)), (7, (1, 91, 0))]:
            assert observe(fn, x) == expected

    def test_input_intervals(self):
        fn = self.export("""places: word
private fn observed(edit calls, val x) -> value
  calls +%= 1
  return x

fn caller(val x) -> calls value accepted
  calls = 0
  value = x
  on fail goto rejected
  guard observed(edit calls, x)? in 1..9
  guard observed(edit calls, x)? in [2, 3, 8]
  return calls, value, 1
  rejected:
  return calls, value, 0
""", [WORD])
        for x in (0, 1, 2, 3, 4, 8, 9, 2**64-1):
            assert observe(fn, x) == (1 + int(1 <= x < 9), x, x in (2, 3, 8))

    def test_byte_membership(self):
        fn = self.export(r"""places: word
private fn counted(edit calls, x) -> n
  calls +%= 1
  return x
fn caller(x) -> calls present other
  calls = 0
  present = counted(edit calls, x)? in b"\0\x3fA\x80\xffA"
  other = 1
  guard !(x in b"\x80\xff") else done
  other = 0
  done:
""", [WORD])
        for x in (*range(257), 2**64-1):
            assert observe(fn, x) == (1, x in (0, 63, 65, 128, 255), x in (128, 255))

    def test_guard_endpoints(self):
        fn = self.export("""places: word
fn caller(val x) -> low high admitted
  low = 0
  high = 0
  guard x in 0..1 else upper
  low = 1
  upper:
  guard x in 18446744073709551614..18446744073709551615 else empty
  high = 1
  empty:
  guard x in 9..2 else done
  return low, high, 1
  done:
  return low, high, 0
""", [WORD])
        for x in (0, 1, 2, 9, 2**64-2, 2**64-1):
            assert observe(fn, x) == (x == 0, x == 2**64-2, 0)

    def test_wrapping_lanes(self):
        source = os.path.relpath(SOURCE, self.work)
        fn = self.export(f"""import {source}
proc caller in val x:word val k:word a?:word b?:word accepted?:word ok = a b accepted err =
  locals checked:word
  call wrap_lanes x k a b ?
  call checked_increment x checked -> fits overflow
fits: set accepted 1
  return ok
overflow: set accepted 0
  return ok
end
""", [WORD, WORD])
        mask = 2**64 - 1
        for x in (0, 1, 2**63, mask):
            for shift in (0, 63, 64, 65):
                assert observe(fn, x, shift) == ((x + 1) & mask, ((x * 3 - 1) << (shift % 64)) & mask, x != mask)


if __name__ == "__main__":
    unittest.main()
