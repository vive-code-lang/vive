"""Native scalar evaluation, short circuits and match arms."""
import ctypes as c
import os
import unittest

from caller import BYTE, Caller, SOURCE, VIVE, WORD, observe


class NativeValues(Caller):
    def test_set_inside_selected_arguments(self):
        fn = self.export("""fn pair(x y:word) -> left right count:word
  return x, y, x +% y
pub fn caller(n:word) -> left right count:word
  return pair(static for i in [3 8] => word(n in [i
    8]))
""", [WORD])
        self.assertEqual([observe(fn, n) for n in (0, 3, 8)], [(0, 0, 0), (1, 0, 1), (1, 1, 2)])
        self.check_framed()

    def test_word_choice_after_edit(self):
        fn = self.export("""fn advance(edit n:word):word
  n +%= 1
  return n
pub fn caller(seed other:word) -> outcome row quotient:word
  n := seed
  pos := if advance(edit n) > other then n else word.min
  n = if pos == 1 then other else n
  top := if n < other then word.max else n
  return pos, top, if pos == 0 then n else n / pos
""", [WORD, WORD])
        assert observe(fn, 0, 0) == (1, 0, 0)
        assert observe(fn, 3, 6) == (0, 2**64 - 1, 4)
        assert observe(fn, 8, 4) == (9, 9, 1)
        self.check_framed("renderedWorker")

    def test_word_fields_after_edit(self):
        fn = self.export("""record Pair first last:word derive copy forget
fn tick(edit p:Pair):word
  p.first = p.first +% 1
  return p.first
places: word
places p:Pair
places q:&Pair
fn pick edit p(..), limit -> chosen
  chosen = if tick(edit p) < limit then first else last
  chosen = if chosen == 0 then last else chosen
fn peek q(..), index -> chosen
  chosen = if index == 0 then first else last
pub fn caller(x y:word) -> chosen viewed other:word
  p := Pair(x,y)
  chosen = pick(edit p,y)
  opposite := fn(n) -> value
    value = if n == 0 then p.last else p.first
  return chosen, peek(&p,x), opposite(x)

""", [WORD, WORD])
        assert observe(fn, 0, 9) == (1, 1, 9)
        assert observe(fn, 8, 3) == (3, 3, 9)
        assert observe(fn, (1 << 64) - 1, 9) == (9, 9, 0)
        self.check_framed()

    def test_nominal_predicates(self):
        source = """domain Code = u8
domain Full = 0..=word.max
domain Active = 1..=1
pub fn caller(ready:bool, n:word) -> value flag required:word
  code := Code(ready)
  return word(code), word(Full(n > 40)), word(Active(n in [42 8]))
"""
        fn = self.export(source, [c.c_bool, WORD])
        assert observe(fn, True, 8) == (1, 0, 1)
        assert observe(fn, False, 42) == (0, 1, 1)
        outputs = [WORD(99) for _ in range(3)]
        assert not fn(True, 9, *(c.byref(v) for v in outputs))
        assert all(v.value == 99 for v in outputs)
        self.check_framed("renderedWorker")
        for expr in ("true", "ready", "x == 0", "x + false", "true + 1"):
            self.source.write_text(f"domain Code = u8\nfn caller(ready:bool, x:Code):Code => {expr}\n")
            self.assert_rejected([VIVE, "check", self.source], "expects Code", "bool", "Use .(")

    def test_boolean_promotion(self):
        fn = self.export("""type Bit = range<0,1,i16>
fn echo(x:bool):bool => x
fn sum(a b:u8):u8 => a + b
pub fn caller(ready flip:bool) -> total echoed saved:word
  x:u8 := ready ^ flip
  y:u8 := echo(ready)
  total = word(sum(ready, x))
  echoed = word(y)
  bit:Bit := ready
  saved = word(bit)
""", [c.c_bool, c.c_bool])
        assert observe(fn, True, False) == (2, 1, 1)
        assert observe(fn, False, True) == (1, 0, 0)
        assert observe(fn, True, True) == (1, 1, 1)
        self.check_framed("renderedWorker")

    def test_boolean_and_literal_width(self):
        fn = self.export("""pub fn caller(flag:bool) -> left right:word
  a:u8 := (255 +% 1) +% flag
  b:u8 := flag +% (255 +% 1)
  return a, b
""", [c.c_bool], outputs=2)
        assert observe(fn, False) == (0, 0)
        assert observe(fn, True) == (1, 1)
        self.check_framed("sourceProgram")

    def test_signed_literal_with_a_boolean_field_or_index(self):
        fn = self.export("""type Flag = bool
record Cell bit:Flag derive copy forget
pub fn caller(flag:bool, index:word) -> signed wrapped indexed:word
  row := Cell(flag)
  flags:Flag[2] := [flag, !flag]
  a := -1 + row.bit
  b := -1 +% row.bit
  c := -1 - flags[index]
  return a.bits, b.bits, c.bits
""", [c.c_bool, WORD])
        assert observe(fn, True, 0) == (0, 0, WORD(-2).value)
        assert observe(fn, False, 0) == (WORD(-1).value,) * 3
        self.check_framed("sourceProgram")

    def test_product_predicates(self):
        fn = self.export("""record Tick enabled:bool level:f32 derive copy forget
pub fn caller(ready:bool, x y:f32) -> same different reflexive:word
  left := Tick(ready, x)
  right := Tick(true, y)
  return left == right, left != right, left == left
""", [c.c_bool, c.c_uint32, c.c_uint32])
        assert observe(fn, True, 0x80000000, 0) == (1, 0, 1)
        assert observe(fn, False, 0x80000000, 0) == (0, 1, 1)
        assert observe(fn, True, 0xff800001, 0xff800001) == (0, 1, 0)
        self.check_framed()

    def test_boolean_conditions(self):
        source = """fn identity<T>(value:T):T => value
fn check(edit count:word):bool
  count += 1
  return true
pub fn caller(x:i16, allowed:bool) -> visits value retryable:word
  count := 0
  ready := identity(x < 0)
  selected := if ready then allowed else false
  a := if !(selected && check(edit count)) then 3 else 7
  b := if check(edit count) != selected then 1 else 0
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

    def test_equal_boolean_literals_share_a_register_until_an_edit(self):
        fn = self.export("""pub fn caller(value:bool) -> equal before after:word
  a:bool := true
  b:bool := true
  equal = a ^ b
  before = a ^ value
  b = value
  after = a ^ b
""", [c.c_bool])
        assert observe(fn, False) == (0, 1, 1)
        assert observe(fn, True) == (0, 0, 0)
        self.check_framed("sourceEvaluation")

    def test_scalar_loan_before_a_later_edit(self):
        fn = self.export("""type Flag = bool
record Cell bit:Flag n:i8 derive copy forget
fn flip(edit p:Cell, permitted:bool):bool
  p.bit = !p.bit
  guard permitted
  return p.bit

pub fn caller(initial allow:bool, n:i8) -> xor chosen after:word
  row := Cell(initial, n)
  on fail return 71, 72, row.bit
  xor = (&row.bit) ^ flip(edit row,allow)
  v:i16 := if (&row.bit) then &row.n else 0
  return xor, v.bits, row.bit
""", [c.c_bool, c.c_bool, c.c_int8])
        assert observe(fn, False, True, -128) == (1, WORD(-128).value, 1)
        assert observe(fn, True, True, 7) == (1, 0, 0)
        assert observe(fn, True, False, 7) == (71, 72, 0)
        self.check_framed("sourceProgram")

    def test_selected_boolean_loan_in_a_condition(self):
        fn = self.export("""fn check(edit hits:word, ready:&bool) -> v:&bool@ready
  hits += 1
  guard ready
  return &ready
pub fn caller(a b pick:bool) -> refused calls after:word
  bit := a
  hits := 0
  on fail return 1, hits, bit
  if (if pick then &bit else check(edit hits, &b))
    bit = !bit
  return 0, hits, bit
""", [c.c_bool] * 3)
        assert observe(fn, True, False, True) == (0, 0, 0)
        assert observe(fn, False, True, False) == (0, 1, 1)
        assert observe(fn, True, False, False) == (1, 1, 1)
        self.check_framed("sourceProgram")

    def test_assign_selected_scalar_loan(self):
        fn = self.export("""pub fn caller(a b:u8, pick:bool) -> wide next same:word
  x := a
  x = if pick then &x else &b
  return &x, (&x) +% 1, x == b
""", [c.c_uint8, c.c_uint8, c.c_bool])
        assert observe(fn, 255, 5, True) == (255, 0, 0)
        assert observe(fn, 255, 5, False) == (5, 6, 1)
        self.check_framed("renderedWorker")

    def test_specialized_integer_reads_an_updated_field(self):
        fn = self.export("""record Row<T> x:T derive copy forget
fn advance<I:integer>(value:I):word
  row := Row(value)
  row.x = row.x +% 1
  return row.x.bits
pub fn caller(value:u8):word => advance(value)
""", [c.c_uint8], outputs=1)
        assert observe(fn, 7) == (8,)
        assert observe(fn, 255) == (0,)
        self.check_framed("sourceProgram", "sourceSafety")

    def test_selected_numeric_loan_before_an_edit(self):
        fn = self.export("""fn hold<T>(x:&T):&T@x => &x
fn value<X>(x:X):X => x
fn bump<I:integer>(edit x:I, y:I, pick:bool):I
  left := &x
  right := &y
  old := value(if pick then left else right)
  x = x +% 1
  return old +% 1
pub fn caller(a b:u8, pick:bool) -> same total current:word
  x := a
  same = (if pick then hold(&x) else hold(&b)) == b
  total = (if pick then hold(&x) else hold(&b)) +% bump(edit x,b,pick)
  return same, total, x
""", [c.c_uint8, c.c_uint8, c.c_bool])
        assert observe(fn, 255, 5, True) == (0, 255, 0)
        assert observe(fn, 128, 128, True) == (1, 1, 129)
        assert observe(fn, 254, 3, False) == (1, 7, 255)
        self.check_framed("sourceProgram", "renderedWorker", "renderedExport")
        self.source.write_text(self.source.read_text().replace("old := value(", "old := hold<I>("))
        self.assert_rejected([VIVE, "check", self.source], "live read span or reference")

    def test_grouped_comparisons(self):
        source = """pub fn caller(x:word, selected:bool) -> left right both:word
  left = if (x < 3) == selected then 7 else 8
  right = if !(selected != (x in 1..3)) then 4 else 5
  both = if 0 < x && x < 3 then 1 else 0
"""
        fn = self.export(source, [WORD, c.c_bool])
        assert observe(fn, 0, True) == (7, 5, 0)
        assert observe(fn, 2, False) == (8, 5, 1)
        assert observe(fn, 2, True) == (7, 4, 1)
        self.check_framed()
        for test in ("x < 3", "x in 1..3"):
            self.source.write_text(source.replace(f"({test})", test))
            self.assert_rejected([VIVE, "check", self.source], "comparison operators require explicit grouping")

    def test_inline_statement(self):
        source = """fn accept(pos:word)
  guard pos != 1

pub fn caller(edit dst:mutbytes, enabled pos:word) -> value count status:word
  level := 0
  active := enabled != 0
  if active then level += 1
  else if pos != 0 then level = 2
  if active then dst[pos] = level
  if active then invoke accept(pos) else refused
  if active then guard pos < 2 else blocked
  count = if active then 3 else 0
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
        source = """fn publish(edit data:mutbytes, index:word)
  data[index] = 26

pub fn caller(edit data:mutbytes, take_first inner:word) -> outer value seen:word
  tag level := 11 4
  if take_first != 0
    if inner != 0 then tag := 19
    else level += 3
  else if inner != 0 then level = 5
  else invoke publish(edit data, 1) else short
  if level > 4 then data[0] = level
  else
    level = 8
    data[0] = tag
  return tag, level, 1
  short:
  return tag, level, 0
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD, WORD])
        data = (c.c_uint8 * 2)(3, 5)
        assert observe(fn, data, 1, 1, 1) == (11, 8, 1) and data[0] == 11
        assert observe(fn, data, 1, 1, 0) == (11, 7, 1) and data[0] == 7
        assert observe(fn, data, 1, 0, 1) == (11, 5, 1) and data[0] == 5
        assert observe(fn, data, 1, 0, 0) == (11, 4, 0) and list(data) == [5, 5]
        assert observe(fn, data, 2, 0, 0) == (11, 8, 1) and list(data) == [11, 26]

    def test_match_precedence(self):
        fn = self.export("""codes Event
  Read=1000 Write=1003 Last=1063 pattern=1042
pub fn caller(x pattern:word) -> selected visits dynamic:word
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
        fn = self.export("""pub fn caller(xb yb:word) -> sum difference input:word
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
        fn = self.export("""fn count(edit visits:word, n:word):word
  visits +%= 1
  return n
pub fn caller(name:bytes, n:word) -> visits category chosen:word
  visits = 0
  match count(edit visits, n)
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
        fn = self.export("""fn tick(edit calls:word, x:word):word
  calls +%= 1
  guard x != 7
  return x
pub fn caller(x:word) -> calls value accepted:word
  calls = 0
  value = 91
  on fail goto refused
  value = 10 +% (if x != 0 then (if x == 1 then tick(edit calls, 2) else tick(edit calls, x)) else 3)
  if (if x != 0 then x == 1 else true) return calls, value, 1
  return calls, value, 2
  refused:
  return calls, value, 0
""", [WORD])
        for x, expected in [(0, (0, 13, 1)), (1, (1, 12, 1)),
                            (3, (1, 13, 2)), (7, (1, 91, 0))]:
            assert observe(fn, x) == expected

    def test_empty_membership_stops_an_implicit_guard(self):
        fn = self.export("""fn tick(edit visits:word):word
  visits +%= 1
  return visits
pub fn caller(edit visits:word, ready:bool) -> first second third:word
  if ready return visits, 7, 1
  guard tick(edit visits) in [] && tick(edit visits) == 2
""", [c.POINTER(WORD), c.c_bool])
        visits = WORD(0)
        assert observe(fn, c.byref(visits), True) == (0, 7, 1)
        outputs = [WORD() for _ in range(3)]
        assert not fn(c.byref(visits), False, *(c.byref(v) for v in outputs))
        assert visits.value == 1
        self.check_framed()

    def test_input_intervals(self):
        fn = self.export("""fn observed(edit calls:word, x:word):word
  calls +%= 1
  return x

pub fn caller(x:word) -> calls value accepted:word
  calls = 0
  value = x
  on fail goto rejected
  guard observed(edit calls, x) in 1..9
  guard observed(edit calls, x) in [2, 3, 8]
  return calls, value, 1
  rejected:
  return calls, value, 0
""", [WORD])
        for x in (0, 1, 2, 3, 4, 8, 9, 2**64-1):
            assert observe(fn, x) == (1 + int(1 <= x < 9), x, x in (2, 3, 8))

    def test_long_byte_set_proof(self):
        keys = "A" * 262_144
        self.source.write_text(f'pub fn caller(x:word):word\n  if x in b"{keys}" return 7\n  return 4\n')
        self.check_framed("renderedWorker")

    def test_byte_membership(self):
        fn = self.export(r"""fn counted(edit calls:word, x:word):word
  calls +%= 1
  return x
pub fn caller(x:word) -> calls present other:word
  calls = 0
  present = counted(edit calls, x) in b"\0\x3fA\x80\xffA"
  other = 1
  guard !(x in b"\x80\xff") else done
  other = 0
  done:
""", [WORD])
        for x in (*range(257), 2**64-1):
            assert observe(fn, x) == (1, x in (0, 63, 65, 128, 255), x in (128, 255))

    def test_guard_endpoints(self):
        fn = self.export("""pub fn caller(x:word) -> low high admitted:word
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
        fn = self.export(f"""import "{source}" (wrap_lanes, checked_increment)
pub fn caller(x k:word) -> a b accepted:word
  a, b = wrap_lanes(x, k)
  if try checked_increment(x) return a, b, 1
  return a, b, 0
""", [WORD, WORD])
        mask = 2**64 - 1
        for x in (0, 1, 2**63, mask):
            for shift in (0, 63, 64, 65):
                assert observe(fn, x, shift) == ((x + 1) & mask, ((x * 3 - 1) << (shift % 64)) & mask, x != mask)


if __name__ == "__main__":
    unittest.main()
