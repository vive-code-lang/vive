"""Scalar domains, literals, comparisons and conditional values."""
import ctypes as c
import json
import subprocess
import unittest

from caller import BYTE, Caller, HERE, NATIVE, OUT, VIVE, WORD, observe


class Scalars(Caller):
    def test_transfer_names_in_conditions(self):
        fn = self.export("""fn fail(key:word)
  if key == 3 fail
record Flags fail:bool derive copy forget
fn classify(fail:bool, row:Flags):word
  if fail
    if !row.fail return 7
  if row.fail && fail return 5
  return 11
pub fn caller(key:word):word
  row := Flags(key == 2)
  if try fail(key) return classify(key != 0, row)
  return 13
""", [WORD])
        assert [observe(fn, key)[0] for key in range(4)] == [11, 7, 5, 13]
        self.check_framed()

    def test_scalar_conversions_use_the_repeated_literal(self):
        fn = self.export("""pub fn caller() -> flag raw offset value sign:word
  n:i8 := .(..-7)
  root:f32 := sqrt(..4)
  return word(..true), f32.from_bits(..22).bits, (n +% 7).bits, word(root), f32(..-0).bits
""", [], outputs=5)
        assert observe(fn) == (1, 22, 0, 2, 0x80000000)
        self.check_framed("sourceProgram", "sourceEvaluation")

        self.source.write_text("pub fn caller():word => u8(..256).bits\n")
        self.assert_rejected([VIVE, "check", self.source], "outside u8")

    def test_shared_word_input_receives_a_checked_conversion(self):
        fn = self.export("""type Shared<T> = &T
fn read<T>(x:Shared<T>):T => x
fn next<T:integer>(v:T):T => v +% 1
pub fn caller(v:i8, y:u8) -> checked wrapped:word
  on fail return 97,0
  return read<word>(.(v)), read<word>(next(y))
""", [c.c_int8, c.c_uint8], outputs=2)
        assert observe(fn, 13, 255) == (13, 0)
        assert observe(fn, 127, 16) == (127, 17)
        assert observe(fn, -1, 16) == (97, 0)
        self.check_framed("sourceProgram")

    def test_conversion_only_publishes_a_successful_call(self):
        fn = self.export("""fn sample(edit visits:word, ok:bool) -> value:word ! value
  visits +%= 1
  if ok then return 19
  fail 37

fn zero<T:integer>() -> value:T => 0

pub fn caller(ok:bool) -> converted direct calls:word
  x := 7
  y := 8
  visits := word(zero())
  on fail return x, y, visits
  x = word(sample(edit visits, ok))
  y = sample(edit visits, false)
  return x, y, visits
""", [c.c_bool])
        assert observe(fn, False) == (7, 8, 1)
        assert observe(fn, True) == (19, 37, 2)
        self.check_framed()

    def test_float_inputs_fix_precision_before_integer_conversion(self):
        fn = self.export("""fn keep<T>(x:T):T => x
fn sum<F:float>(a b:F):F => a + b
pub fn caller(n:u8, pick:bool) -> selected rounded:word
  x := f32(n)
  return u8(keep(if pick then x else x + 1.0)), u32(sum(16777216.0, x + 0.0))
""", [c.c_uint8, c.c_bool], outputs=2)
        assert observe(fn, 1, True) == (1, 16777216)
        assert observe(fn, 3, False) == (4, 16777220)
        assert not fn(255, False, c.byref(WORD()), c.byref(WORD()))
        self.check_framed("sourceProgram")

    def test_aggregate_requires_explicit_float_conversion(self):
        source = """record Sample value:u8 derive copy forget
fn sample<F:float>(x:F):Sample => Sample(u8(x))
pub fn caller(x:f32):word
  on fail return 256
  row := sample(x)
  return word(row.value)
"""
        fn = self.export(source, [c.c_uint32])
        assert observe(fn, 0x40700000)[0] == 3
        assert observe(fn, 0xbf800000)[0] == 256
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("Sample(u8(x))", "Sample(x)"))
        self.assert_rejected([VIVE, "check", self.source], "expected u8, found F")

    def test_invalid_alias_identifies_its_declaration(self):
        self.source.write_text("""type Byte = u8
type Pair<T,T> = T
pub fn caller(n:word):word => word(Byte(n))
""")
        self.assert_rejected([VIVE, "check", self.source], ":2: duplicate type parameter 'Pair.T'")

    def test_alias_inputs_determine_precision_before_the_result(self):
        fn = self.export("""type Same<U> = U
record Pair<A,B> repr C left:A right:B derive copy forget
fn step<I:integer>(x:Same<I>):I => x +% 1
fn bump<I:integer,J:integer>(p:Pair<I,Same<J>>):I => I(p.left) +% 1
pub fn caller(n:u8) -> next inferred explicit:word
  p:Pair<u8,u16> := Pair(n, 300)
  return step(n), bump(p), bump<word,u16>(Pair(word(p.left),p.right))
""", [c.c_uint8])
        assert observe(fn, 255) == (0, 0, 256)
        self.check_framed("sourceProgram")

    def test_generic_result_alias_keeps_a_negative_input_signed(self):
        fn = self.export("""type Same<T> = T
fn sample<T>(edit n:word,x:T):Same<T>
  n = n +% 1
  return x
pub fn caller(p:bool) -> bits visits:word
  n := 0
  v := sample(edit n,-1) +% p
  return v.bits & 511,n
""", [c.c_bool], outputs=2)
        assert observe(fn, False) == (511, 1)
        assert observe(fn, True) == (0, 1)
        self.check_framed("sourceProgram")

    def test_alias_result_uses_the_workers_slot_type(self):
        fn = self.export("""type Mark<I> = I
fn next<I:integer>(x:u8,v:I):Mark<I> => I(sizeof<I>())
fn pair<I:integer>(edit c:u8,x:u8) -> value:I,peer:Mark<I>
  c = x
  return I(x),I(x)
fn bump<I:integer>(x:Mark<I>):I => I(255) +% 1
pub fn caller(n:u8) -> ordinary complete retained:word
  x:Mark<u8> := n
  y := u16(n)
  p := next(x,y)
  cell := n
  using rows:u8[2] := .(0,0)
  let z t:u16
  invoke pair(edit cell,x,z,q)?
  invoke pair(edit rows[0],x,t,h)?
  r:Mark<u8> := u8(next<u16>(x,y))
  w:u16 := bump(r)
  return word(p) +% word(bump(p)), word(bump(q)) +% word(bump(h)), word(w)
""", [c.c_uint8])
        assert observe(fn, 255) == (258, 512, 0)
        self.check_framed("sourceProgram", "sourceResidentEdit")

    def test_literal_slot_uses_the_callers_bound(self):
        fn = self.export("""record Label repr C code:u8 derive copy forget
fn width<I>(n:I):word => sizeof<I>()
fn open_width<P>(x:P):word => width(0)
fn int_width<P:integer>(x:P):word => width<P>(0)
pub fn caller(n:u8) -> unbounded bounded label:word
  short := u16(n)
  other := Label(n)
  return open_width(short), int_width(short), open_width(other)
""", [c.c_uint8])
        assert observe(fn, 7) == (8, 2, 8)
        self.check_framed("sourceProgram")

    def test_parallel_calls_select_independent_widths_for_the_same_input(self):
        fn = self.export("""fn step<I:integer>(x:u8):word => word(I(x) +% 1)
pub fn caller(n:u8) -> direct narrow wide:word !{spawn}
  invoke parallel step<u8>(n,a) | step<word>(n,b)?
  return step<u8>(n), a, b
""", [c.c_uint8])
        assert observe(fn, 255) == (0, 0, 256)
        self.check_framed("sourceProgram", "sourceSchedule", "sourceInterleaving")

    def test_integer_widths_in_complete_frames(self):
        fn = self.export("""type Mark<I> = I
fn size<I:integer>(tag:Mark<I>, n:I):word => sizeof<I>()
fn value<I:integer>(n:I):I => n
pub fn caller(n:u8) -> bytes widened total:word !{spawn}
  tag:Mark<u8> := n
  invoke size(tag, 255, width)?
  let wide:u16
  invoke value(256, wide)?
  invoke parallel value(255, left) | value(255, right)?
  return width, word(wide), left +% right
""", [c.c_uint8])
        assert observe(fn, 255) == (1, 256, 510)
        self.check_framed("sourceProgram", "sourceSchedule", "sourceInterleaving")
        self.source.write_text(self.source.read_text().replace("size(tag, 255", "size(tag, 256"))
        self.assert_rejected([VIVE, "check", self.source], "outside u8")

    def test_storage_handler_literal_precision(self):
        fn = self.export("""fn roundValue<F:float>(edit item:u8, amount:F):F => amount
pub fn caller(n:u8) -> single negative:word
  using cells:u8[1] := [n]
  let rounded:f32
  edit.call(roundValue, cells, 0, 16777217, rounded)?
  edit.call(roundValue, cells, 0, -0.0, zero)?
  return rounded.bits, zero.bits
""", [c.c_uint8])
        assert observe(fn, 3)[:2] == (0x4b800000, 0x8000000000000000)
        self.check_framed("sourceProgram", "sourceResidentEdit")

    def test_generic_precision_shadows_type_alias(self):
        fn = self.export("""type Tag = u32
fn bump<Tag:integer>(x:Tag):word => word(x +% 1)
pub fn caller(n:word) -> computed bound wide:word
  small := u8(n)
  return bump(u8(n)), bump(small), bump(u32(n))
""", [WORD])
        assert observe(fn, 255) == (0, 0, 256)
        self.check_framed("sourceProgram")

    def test_alias_endpoints_accept_explicit_type_arguments(self):
        fn = self.export("""type Mark<V> = V
fn extent<I,V>(x:Mark<V>):word => sizeof<I>()
fn lower<T:integer>(n:T):word
  peer:Mark<T> := n
  return extent<u8,T>(Mark<T>.min +% peer)
pub fn caller(n:u16) -> direct ordered reversed item special generic:word
  b:Mark<u16> := n
  static top := Mark<u16>.max
  bound := extent<u8,word>(Mark<word>.max)
  first := extent<u8,u16>(top +% b)
  second := extent<u32,u16>(b +% top)
  element := extent<u8,u16>([Mark<u16>.max,b][1])
  floating := extent<u8,f32>(Mark<f32>.nan)
  return bound, first, second, element, floating, lower(n)
""", [c.c_uint16], outputs=6)
        assert observe(fn, 1) == (1, 1, 4, 1, 1, 1)
        self.check_framed("sourceProgram")

    def test_layout_words_bound_guards_and_branches(self):
        fn = self.export("""pub fn caller(n:word):word
  on fail return 0
  guard n in word.msb_mask..=word.max
  if n in 0..=word.msb_mask return 1
  return 2
""", [WORD])
        assert [observe(fn, n)[0] for n in (0, 2**63 - 1, 2**63, 2**64 - 1)] == [0, 0, 1, 2]
        self.check_framed()

    def test_empty_membership_reads_each_subject_and_takes_only_the_miss_edge(self):
        fn = self.export("""fn next(edit n:word):word
  n += 1
  return n
pub fn caller(x:word):word
  n := x
  let first:word
  if !(next(edit n) in [])
    first = n
  if next(edit n) in b"" return 0
  return first + n
""", [WORD])
        assert observe(fn, 8)[0] == 19
        self.check_framed()
        self.source.write_text(self.source.read_text().replace("next(edit n) in []", "first in []"))
        self.assert_rejected([VIVE, "check", self.source], "'first' is not definitely live")
        for terms in ('[]', 'b""', '2..1'):
            self.source.write_text(f"pub fn caller(x:f32)\n  guard x in {terms}\n")
            self.assert_rejected([VIVE, "check", self.source], "expected word")

    def test_appending_a_member_cannot_turn_a_negative_into_subtraction(self):
        src = """pub fn caller(x:i8) -> plain extended difference:word
  static five := i8(5)
  static separate := i8(-2) in [five -2]
  guard separate && i8(-2) in [5, -2, 9]
  guard i8(3) in [5-2, 9] && i8(3) in [5 - 2, 9]
  guard i8(0) in [-7, -2, -0, 9]
  return x in [5 -2], x in [five, -2, 9], x in [(5 -2), 9]
"""
        fn = self.export(src, [c.c_int8])
        for value, expected in [(5, (1, 1, 0)), (-2, (1, 1, 0)), (3, (0, 0, 1)), (9, (0, 1, 1))]:
            self.assertEqual(observe(fn, value), expected)
        self.check_framed()
        for cells in ("5 -2, 9", "five -2, (9)", "9, 5 -0b10", "-5 -2, 9"):
            for prefix in ("static matchFound := i8(3)", "guard x"):
                with self.subTest(cells=cells, prefix=prefix):
                    self.source.write_text("pub fn caller(x:i8)\n  static five := i8(5)\n"
                                           f"  {prefix} in [{cells}]\n")
                    self.assert_rejected([VIVE, "check", self.source], "ambiguous set member",
                                         "comma", "parenthesize")

    def test_signed_set_members_require_a_plain_first_cell(self):
        src = """family Sets()
  static bottom := i8(-128)
  pub fn caller(x:i8) -> complement negated difference:word
    static picked := i8(4) in [if -2 == -2 then 4 else 6, 9]
    guard picked && i8(-2) in [bottom -2]
    guard i8(3) in 5 -2..=7 -2
    return x in [~ -2, 9], x in [9, - ~ -2], x in [- 5 -2, 9]
instantiate Sets()
"""
        fn = self.export(src, [c.c_int8])
        for value, expected in [(1, (1, 0, 0)), (-1, (0, 1, 0)), (-7, (0, 0, 1)),
                                (-2, (0, 0, 0)), (9, (1, 1, 1))]:
            self.assertEqual(observe(fn, value), expected)
        self.check_framed("sourceProgram")
        for members in ("bottom -2, 9", "9, bottom -2", "9,bottom -2"):
            with self.subTest(members=members):
                self.source.write_text(src.replace("[bottom -2]", f"[{members}]"))
                self.assert_rejected([VIVE, "check", self.source], "ambiguous set member")

    def test_membership_preserves_integer_values(self):
        src = r"""domain Count = 1..=9
pub fn caller(x:u64, key:word, ch:i16) -> listed bounded quoted:word
  n := Count(key)
  low := Count(2)
  static zero := u8(255) +% 1
  static inside := u8(1) in (u8.max +% 1)..=1 && 255 in b"\xff"
  guard inside
  guard 0 in [zero 3]
  static for `in` sign value in [99 -1 3]
    static picked := i16(-1) in [sign value]
    guard picked && `in` == 99 && i16(-1) in [zero sign value]
  static member := word(2)
  static found := i8(2) in [member -2]
  guard found && i8(-2) in [member -2]
  guard n in 0..10
  guard u8(1) in (255 +% 1)..=1
  guard !((-1) in b"\xff")
  return x in [zero, ~u64(0)], n in low..10, ch in b"A\xff"
"""
        fn = self.export(src, [WORD, WORD, c.c_int16])
        assert observe(fn, 2**64 - 1, 9, 255) == (1, 1, 1)
        assert observe(fn, 255, 1, -1) == (0, 0, 0)
        self.check_framed()
        self.source.write_text(src.replace("low := Count(2)", "low := word(2)"))
        self.assert_rejected([VIVE, "check", self.source], "Count")
        self.source.write_text(src.replace("u8(1) in (u8.max +% 1)..=1", "i8(1) in [1 128]"))
        self.assert_rejected([VIVE, "check", self.source], "outside i8")

    def test_ambient_policy_preserves_integer_wrapping(self):
        fn = self.export("""pub fn caller [wrapping ambient] (x:u8, y:word) -> byte wide:word
  static step := u8.max + 2
  static stride := 1 << 64
  guard x in [-u8(1)]
  return x + step, y + stride
""", [c.c_uint8, WORD])
        assert observe(fn, 255, 2**64-1)[:2] == (0, 0)
        self.check_framed()

    def test_negative_literal_and_word_negation(self):
        source = """type Band = range<20,40,u8>
pub fn caller [wrapping] (x:word) -> below stepped raw:word
  static before := word(-0 < Band(20))
  return before, x + -word(1), word.from_bits(-1)
"""
        assert observe(self.export(source, [WORD]), 1) == (1, 0, 2**64 - 1)
        self.check_framed()
        self.source.write_text(source.replace("-word(1)", "-1"))
        self.assert_rejected([VIVE, "check", self.source], "literal -1 is outside word")

    def test_scheduler_keeps_signed_word_results(self):
        fn = self.export("""pub type Key = i64
pub fn caller(id:Key) -> echoed:Key least:Key ready:bool
  echoed = id
  least = -9223372036854775808
  ready = true
""", [c.c_int64])
        assert observe(fn, -19) == (2**64 - 19, 2**63, 1)
        self.check_framed("scheduler")

    def test_static_integer_width(self):
        source = """pub fn caller() -> low stride signed:word
  static byte := u8(255) +% 1
  static step := 1 << u8(8)
  static sign := word(i8(-128) >>% u16(9) == -64)
  return byte, step, sign
"""
        assert observe(self.export(source, [])) == (0, 256, 1)
        self.source.write_text(source.replace("+% 1", "+ 1"))
        self.assert_rejected([VIVE, "check", self.source], "outside u8")

    def test_static_extrema_preserve_each_pair(self):
        source = """fn max(a b c:word):word => a + b + c
pub fn caller(x:u8) -> least wrapped found:word
  static low := min(255 +% 1, 2, u8(1), word(7))
  static top := max(u8(1), max(2 255))
  return low, top +% 1, x in [max(1, 2, 3)]
"""
        fn = self.export(source, [c.c_uint8])
        assert observe(fn, 3) == (0, 0, 1)
        assert observe(fn, 4) == (0, 0, 0)
        self.check_framed()
        self.source.write_text(source.replace("max(1, 2, 3)", "`max`(1, 2, 3)"))
        self.assert_rejected([VIVE, "check", self.source], "constant integer expression")
        self.source.write_text("pub fn caller():word\n  static top := max(2 255\n")
        self.assert_rejected([VIVE, "check", self.source], "expected ), found <eof>")

    def test_static_integer_bindings_keep_their_width(self):
        source = """family Mask(arg, width=u8(1))
  static top := arg - 0
  static codes Bounds columns value:u16
    static for n in [arg]
      Full n
  record Cell items:array<u8,width> derive copy forget
  fn wrap{top}():word
    guard Bounds::Full.value == top
    guard sizeof<array<u8,((width))>>() == sizeof<array<u8,(3 - 2)>>()
    guard {arg} +% 1 == 0
    data:u8[width] := [top +% 1]
    item := Cell(data)
    return word(item.items[0])
instantiate Mask(u8(0xff))

pub fn caller() -> low sign wide:word
  static floor := i8(-128)
  static shifted := floor >>% 9
  static n := word(1)
  values:word[n] := [wrap255()]
  return values[0], shifted.bits, n +% u8(255)
"""
        assert observe(self.export(source, [])) == (0, WORD(-64).value, 256)
        self.check_framed()
        self.source.write_text(source.replace("static n := word(1)", "static for i in ..floor\n    fail"))
        self.assert_rejected([VIVE, "check", self.source], "negative static range bound")

        self.source.write_text(source.replace("width=u8(1)", "width=(u8(0 1))"))
        self.assert_rejected([VIVE, "check", self.source], "keep the name or integer together")
        for supplied in ("(u8(300))", "(Other(300))", "i8(-1)"):
            self.source.write_text(f"""family Make(n)
  static codes Tags
    Tag=n
instantiate Make({supplied})
pub fn caller():word => Tags::Tag
""")
            self.assert_rejected([VIVE, "check", self.source], "nonnegative integer or scalar member")

    def test_nested_computations_borrow_at_the_requested_width(self):
        fn = self.export("""fn sample<F:float>(x:&F):F => x
fn read_int<I:integer>(x:&I):I => x
pub fn caller(convert:bool) -> direct fused number:word
  a := f32(sample(sample(18014399583223809)))
  b := f32(sample(fma(1, sample(18014399583223809), 0)))
  if convert
    w:word := read_int(read_int(-1))
    return a.bits, b.bits, w
  n:u8 := read_int(read_int(255 +% 1))
  return a.bits, b.bits, n.bits
""", [c.c_bool])
        assert observe(fn, False) == (0x5a800001, 0x5a800001, 0)
        assert not fn(True, WORD(), WORD(), WORD())
        self.check_framed("sourceProgram")

    def test_shared_integer_operands(self):
        fn = self.export("""fn add<T:integer>(edit total:T, d:&T)
  total += d
fn widen(step:&i8, k:&u8):i16
  next := (1 +% step) >>% k
  if step in -128..=-1 return next
  return i16(1000) + next
pub fn caller(n:i8,k:u8) -> shifted total ok:word
  shifted = widen(&n, &k).bits
  x:i8 := 1
  if try `add`(edit x, &n)
    return shifted, x.bits, 1
  return shifted, x.bits, 0
""", [c.c_int8, c.c_uint8])
        assert observe(fn, -128, 9) == (WORD(-64).value, WORD(-127).value, 1)
        assert observe(fn, 127, 9) == (936, 1, 0)
        self.check_framed()

    def test_shared_float_and_boolean_operands(self):
        fn = self.export("""fn choose<T:float>(a:&T):T
  c := a + 0.5
  return max(c, a)
fn choose_bool(x:&bool):bool => x != true
pub fn caller(bits:word, flag:bool) -> sum flipped before:word
  x := f32.from_bits(bits)
  before = x.bits
  sum = choose(&x).bits
  flipped = choose_bool(&flag)
""", [WORD, c.c_bool])
        assert observe(fn, 0x3f800000, True) == (0x3fc00000, 0, 0x3f800000)
        assert observe(fn, 0x80000000, False) == (0x3f000000, 1, 0x80000000)
        self.check_framed()

    def test_returned_type_arguments_fix_integer_and_float_precision(self):
        fn = self.export("""record Mark<I> tag:u8 derive copy forget
record Box<T> item:T derive copy forget
fn unwrap<T>(x:Box<T>):T => x.item
fn id<T>(x:T):T => x
fn choose<T>(flag:bool, a b:T):T => if flag then a else b
fn produce<I>(v:I):Mark<I> => Mark<I>(0)
fn pick<I>(tag:Mark<I>, y:I):I => y
fn sum<F:float>(a b:F):F => a + b
pub fn caller(n:u8) -> total signed bits:word
  neg := Mark<i64>(n)
  w := pick(produce(word(n)), 255) +% n
  s := pick(choose(n == 0, id(x:neg), neg), -128) -% i8(1)
  box := Box(produce(f32(1)))
  f := sum(1.0, pick(unwrap(box), 16777216.0))
  return w, if s == -129 then 1 else 0, f.bits
""", [c.c_uint8])
        assert observe(fn, 0) == (255, 1, 0x4B800000)
        assert observe(fn, 255) == (510, 1, 0x4B800000)
        self.check_framed("sourceProgram")

    def test_a_reborrow_keeps_the_referents_type_arguments(self):
        fn = self.export("""type Held<I> = &I
type Same<T> = T
fn loan<T>(x:&T):&T@x => &x
fn next<I:integer>(x:&I,d:Same<u8>):I => I(x) +% I(d)
fn value<I:integer>(x:I):I => I(x) +% 1
fn read(x:Same<Held<u8>>) -> bare direct returned:word
  return value(x), next(x, loan(.(1))), value(loan(x))
pub fn caller(n:u8) -> bare direct returned:word => read(&n)
""", [c.c_uint8])
        assert observe(fn, 255) == (0, 0, 0)
        assert observe(fn, 23) == (24, 24, 24)
        self.check_framed("sourceProgram")

    def test_explicit_call_type_fixes_precision_inside_arithmetic(self):
        fn = self.export("""fn add<I:integer>(x:u8, y:I):I => I(x) +% y
pub fn caller(n:u8) -> direct compound other:word
  raw:u16 := add(n, 65535) +% 1
  keep := add<i64>(n, 0) +% 1 == 256
  return add<u8>(n, 0) +% 1, (255 +% 1) +% add<u8>(n, 14), if keep then raw else 0
""", [c.c_uint8])
        assert observe(fn, 255) == (0, 13, 255)
        assert observe(fn, 1) == (2, 15, 0)
        self.check_framed("sourceProgram")

    def test_shared_local_keeps_its_value_and_precision_across_choices(self):
        fn = self.export("""fn read<I:integer>(x:&I) => x
fn hold<I>(x:&I):&I@x => &x
fn choose<I:integer>(a b:&I, yes:bool):I
  grant := if yes then hold(a) else hold(b)
  return read(grant)
fn step<I:integer>(x:I):I => x +% 1
pub fn caller(a b:u8, flag:bool) -> prior named computed:word
  n := a
  x := &n
  saved:u8 := x
  n = n +% 1
  left := &saved
  right := &b
  prior = choose(left, &n, flag)
  named = step(if flag then left else right)
  computed = step(if flag then hold(left) else hold(right))
""", [c.c_uint8, c.c_uint8, c.c_bool])
        assert observe(fn, 255, 2, True) == (255, 0, 0)
        assert observe(fn, 255, 2, False) == (0, 3, 3)
        self.check_framed("sourceProgram")

    def test_generic_choice_can_borrow_one_computed_scalar(self):
        fn = self.export("""fn advance<T:integer>(x:T):T => x +% 1
fn hold<T>(v:&T):&T@v => &v
fn pick<T:integer>(p:bool,x y:T):word
  r := if p then &x else hold(advance(.(y)))
  return r.bits
pub fn caller(p:bool,x y:i16):word
  small := i8(x)
  chosen:i16 := if p then hold(&small) else hold(&y)
  small = 0
  return pick(p,chosen,y)
""", [c.c_bool, c.c_int16, c.c_int16])
        assert observe(fn, True, -1, 32767)[0] == WORD(-1).value
        assert observe(fn, False, -1, 32767)[0] == WORD(-32768).value
        self.check_framed("sourceProgram")
        source = self.source.read_text()
        self.source.write_text(source.replace("chosen:i16 :=", "chosen :="))
        self.assert_rejected([VIVE, "check", self.source], "ref<i8>", "ref<i16>", "give the result a scalar type")
        self.source.write_text(source.replace(
            "if p then hold(&small) else hold(&y)", "hold(if p then &small else &y)"))
        self.assert_rejected([VIVE, "check", self.source], "expected ref", "lend a copy")

    def test_generic_scalar_destination_reads_the_selected_loan(self):
        fn = self.export("""fn hold<T>(x:&T):&T@x => &x
fn save<T:integer>(p:bool,x:T,y:i64):T
  n := x
  saved:T := if p then &n else hold(.(y))
  n = T(0)
  return saved
pub fn caller(p:bool,y:i64):word => word(save(p,u8(7),y))
""", [c.c_bool, c.c_int64], outputs=1)
        assert observe(fn, True, -1)[0] == 7
        assert observe(fn, False, 255)[0] == 255
        assert not fn(False, 256, c.byref(WORD()))
        self.check_framed("sourceProgram")
        self.source.write_text("fn pick<T:integer>(x:&T,y:&u16,p:bool) => if p then x else y\n")
        self.assert_rejected([VIVE, "check", self.source], "ref<T>", "ref<u16>", "give the result a scalar type")

    def test_returned_reference_choices_keep_the_reached_lenders(self):
        source = """fn hold<K:integer>(x:&word, width:word):&word@x
  guard sizeof<K>() == width
  return &x
methods hold
fn through<T>(v:&T):&T@v => &v
fn larger(a b:&word):&word@a|b
  if a > b
    return &a
  return &b
fn choose(x y:&word, pick:bool):&word@x|y
  r := if pick then &x else larger(&x,&y)
  return &r
pub fn caller(pick:bool, index:word):word
  n:word := 11
  rows:word[2] := [19,31]
  a := through(if pick then hold<u8>(hold<u8>(&n,1),1) else rows[index].hold<u16>(width: 2))
  b := choose(&n,&rows[1],pick)
  return word(a) + word(b)
"""
        fn = self.export(source, [c.c_bool, WORD])
        assert observe(fn, True, 2)[0] == 22
        assert observe(fn, False, 0)[0] == 50
        assert not fn(False, 2, c.byref(WORD()), c.byref(WORD()), c.byref(WORD()))
        self.check_framed("sourceOwnership", "selectedExecution")
        self.source.write_text(source.replace("@x|y", "@x"))
        self.assert_rejected([VIVE, "check", self.source], "must derive from 'x'")
        for place in ("n", "rows[0]"):
            self.source.write_text(source.replace("  b :=", f"  {place} = 7\n  b :="))
            self.assert_rejected([VIVE, "check", self.source], "live read span or reference")

    def test_window_choice_keeps_the_first_element_type(self):
        fn = self.export("""type Row<T> = T[]
fn bits<F:float>(tag:word, n:F):word => tag +% n.bits
fn read<F:float>(row:Row<word>, n:F):word => bits(row[0], n)
pub fn caller(first:bool) -> bound direct:word
  left:word[2] := [11,13]
  right:word[2] := [29,31]
  a := if first then left[..] else right[..]
  return bits<f32>(a[0],1.25), read<f32>(if first then left[..] else right[..],1.25)
""", [c.c_bool], outputs=2)
        assert observe(fn, True) == (11 + 0x3fa00000,) * 2
        assert observe(fn, False) == (29 + 0x3fa00000,) * 2
        self.check_framed("sourceProgram")

    def test_byte_descriptor_choices_support_explicit_float_precision(self):
        fn = self.export("""fn bits<F:float>(tag:bytes, n:F):word => tag[0] +% n.bits
pub fn caller(first:bool) -> whole cut field mixed:word
  a:bytes := "A"
  b:bytes := "B"
  octets:u8[1] := [66]
  chosen := if first then a else b
  raw := bits(if first then octets[..] else a,1.25)
  return bits<f32>(chosen,1.25), bits(if first then b[..] else a,1.25), bits(if first then b.u8.bytes else a,1.25), raw
""", [c.c_bool], outputs=4)
        for flag, left, right in [(True, 65, 66), (False, 66, 65)]:
            fresh = right + 0x3ff4000000000000
            assert observe(fn, flag) == (left + 0x3fa00000, fresh, fresh, fresh)
        self.check_framed("sourceProgram")

    def test_byte_choice_uses_the_shared_descriptor(self):
        fn = self.export("""fn keep(x:bytes) -> v:bytes@x
  return x
fn score<F:integer>(x:bytes, n:F):word => F.bit_width +% x[0]
pub fn caller(first:bool) -> held inline exact total:word
  a:bytes := "A"
  b:bytes := "B"
  v := if first then a else b
  nested := if first then (if first then a else a) else b
  x := nested[0]
  sum := x + x + x + x
  direct := score(if first then a else b,0)
  return score(v,0), direct, score<u32>(if first then keep(a) else b,0), word(sum)
""", [c.c_bool], outputs=4)
        for first, byte in [(True, 65), (False, 66)]:
            assert observe(fn, first) == (byte + 64, byte + 64, byte + 32, byte * 4)
        self.check_framed("sourceProgram")

    def test_reference_choices_pair_lenders_without_reordering_arguments(self):
        fn = self.export("""record Box x:word derive copy forget
fn left(a:&word, b:&Box, p:bool):&word@a|b => if p then &a else &b.x
fn right(b:&Box, a:&word, p:bool):&word@a|b => left(a,b,p)
fn advance(edit i:word):word
  previous := i
  i = i + 1
  return previous
pub fn caller(k p:bool, index:word):word
  ns:word[2] := [11,13]
  rows:Box[2] := [Box(31),Box(33)]
  i := index
  r := if k then left(&ns[advance(edit i)],&rows[advance(edit i)],p) else right(&rows[advance(edit i)],&ns[advance(edit i)],p)
  return 100*i + word(r)
""", [c.c_bool, c.c_bool, WORD])
        for order, value, field in ((True, 211, 233), (False, 213, 231)):
            assert observe(fn, order, True, 0)[0] == value
            assert observe(fn, order, False, 0)[0] == field
            assert not fn(order, True, 1, c.byref(WORD()), c.byref(WORD()), c.byref(WORD()))
        self.check_framed("sourceOwnership", "selectedExecution")

    def test_negated_generic_result_keeps_its_width(self):
        fn = self.export("""record Step<I,T> delta:I tag:T derive copy forget
fn id<T>(x:T):T => x
pub fn caller(n:i8) -> value offset:word
  v := -id(n)
  w := id(-(.(n) + [Step(i16(1), 0)][0].delta))
  return v.bits, w.bits
""", [c.c_int8], outputs=2)
        assert observe(fn, -3) == (3, 2)
        assert observe(fn, 127)[1] == WORD(-128).value
        assert not fn(-128, c.byref(WORD()), c.byref(WORD()))
        self.check_framed("selectedExecution")

    def test_rendered_choice_of_local_record_fields(self):
        for ty, abi, a, b in (
            ("i16", c.c_int16, -2, 7),
            ("f32", c.c_uint32, 0x80000000, 0x7f800123),
            ("f64", WORD, 0xfff0000000000123, 0x8000000000000000),
        ):
            fn = self.export(f"""record Pair<T> repr C left:T right:T derive copy forget
pub fn caller(p:bool,a b:{ty}):word
  row := Pair(a,b)
  r := if p then &row.left else &row.right
  return r.bits
""", [c.c_bool, abi, abi])
            assert observe(fn, True, a, b)[0] == WORD(a).value
            assert observe(fn, False, a, b)[0] == WORD(b).value
            self.check_framed("renderedWorker", "renderedExport")

    def test_rendered_choice_of_scalar_addresses(self):
        fn = self.export("""pub fn caller(p:bool,a b:i8):word
  r := if p then &a else &b
  return r.bits
""", [c.c_bool, c.c_int8, c.c_int8])
        assert observe(fn, True, -128, 127)[0] == WORD(-128).value
        assert observe(fn, False, -128, 127)[0] == 127
        self.check_framed("renderedWorker", "renderedExport")

    def test_rendered_widening_of_a_generic_loan(self):
        fn = self.export("""fn read<T:integer>(v:&T):word => word(v)
pub fn caller(x:u16):word => read(&x)
""", [c.c_uint16])
        assert observe(fn, 65535)[0] == 65535
        self.check_framed("renderedWorker", "renderedExport")

    def test_rendered_scalar_copies_beside_a_loan(self):
        fn = self.export("""fn sum<T:integer>(a b:T):word => a.bits +% b.bits
fn via<T:integer>(p:&T,a b:T):word
  total := sum(a,b)
  return total +% p.bits
pub fn caller(x:i16):word => via(&x,x,x)
""", [c.c_int16])
        assert observe(fn, -32768)[0] == WORD(-98304).value
        self.check_framed("renderedWorker", "renderedExport")

    def test_rendered_field_loan_through_two_calls(self):
        fn = self.export("""record Pair<T> repr C left:T right:T derive copy forget
fn pick<T>(p:bool,x:&Pair<T>):&T@x
  r := if p then &x.left else &x.right
  return &r
fn relay<T>(p:bool,x:&Pair<T>):&T@x => pick(p,x)
pub fn caller(p:bool,a b:i16):word
  row := Pair(a,b)
  r := relay(p,row)
  return r.bits
""", [c.c_bool, c.c_int16, c.c_int16])
        assert observe(fn, True, -1, 42)[0] == WORD(-1).value
        assert observe(fn, False, -1, 42)[0] == 42
        self.check_framed("renderedWorker", "renderedExport")

    def test_selected_loan_keeps_width_of_computed_field(self):
        fn = self.export("""record Box<T> value:T derive copy forget
fn id<T>(x:T):T => x
fn field<T>(row:&Box<T>):&T@row => &row.value
pub fn caller(p:bool,n:u8):word
  old := Box(n)
  r := if p then field(Box(value:id(old).value +% 1)) else field(old)
  return word(r)
""", [c.c_bool, c.c_uint8])
        assert observe(fn, True, 255)[0] == 0
        assert observe(fn, False, 255)[0] == 255
        self.check_framed("sourceOwnership", "selectedExecution")

    def test_a_window_and_a_whole_loan_share_a_fresh_buffer(self):
        fn = self.export("""fn issue<I:integer>(n:I):buffer<I>
  using on fail xs := buffer.init<I>(1)
  item := n
  buffer.put(xs,item)?
  return move xs
fn first<I:integer>(xs:I[]):&I@xs => &xs[0]
fn head<I:integer>(xs:&buffer<I>):&I@xs => &xs[0]
pub fn caller(n:word):word
  v:&u8 := if n == 0 then first(issue(u8(7))) else head(issue(.(n)))
  return v.bits
""", [WORD], outputs=1)
        assert observe(fn, 0) == (7,)
        assert observe(fn, 37) == (37,)
        assert not fn(999, c.byref(WORD()))
        self.check_framed("sourceProgram", "sourceOwnership")

    def test_window_element_context_reaches_a_borrowed_array(self):
        source = """domain Grade = 3..=19
fn pack<I:integer>(n:I):array<I,1> => [n]
fn hold<T>(x:&T):&T@x => &x
fn first(xs:Grade[]):word => word(xs[0])
pub fn caller(x:word):word => first(hold(pack(.(x))))
"""
        fn = self.export(source, [WORD], outputs=1)
        assert observe(fn, 7) == (7,)
        assert not fn(20, c.byref(WORD()))
        self.check_framed("sourceProgram", "sourceOwnership")
        self.source.write_text(source.replace("pack(.(x))", "pack(x)"))
        self.assert_rejected([VIVE, "check", self.source], "slice<Grade>", "slice<word>")

    def test_a_slice_of_a_copied_field_keeps_the_copy(self):
        source = """record Packet row:word[2] seal:owner
fn issue(n:word):Packet => Packet([n,7],owner.from(n))
fn keep<T>(v:&T):&T@v => &v
fn point(xs:word[],i:word):&word@xs => &xs[i]
pub fn caller(p:bool,i:word):word
  spare := 31
  r := match p
    true => point(keep(keep(issue(5)).row),i)
    _ => &spare
  return word(r)
"""
        fn = self.export(source, [c.c_bool, WORD], outputs=1)
        assert observe(fn, True, 1) == (7,)
        assert observe(fn, False, 2) == (31,)
        self.check_framed("sourceOwnership", "selectedExecution")
        self.source.write_text(source.replace("keep(issue(5)).row", "&keep(issue(5)).row"))
        self.assert_rejected([VIVE, "check", self.source], "Borrowing arms must keep")

    def test_float_choice_reads_a_fresh_loan_beside_a_value(self):
        source = """record Ticket<F> data:owner amount:F
fn issue<F:float>(x:F):Ticket<F> => Ticket(owner.from(1),x)
fn amount<F>(t:&Ticket<F>):&F@t => &t.amount
pub fn caller(p:bool):word
  h:f32 := -0.0
  item := if p then amount(issue(18014399583223809.0)) else h
  h = 1.25
  return item.bits
"""
        fn = self.export(source, [c.c_bool], outputs=1)
        assert observe(fn, True) == (0x5a800001,)
        assert observe(fn, False) == (0x80000000,)
        self.check_framed()
        loans = source.replace("else h", "else &h")
        self.source.write_text(loans)
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"], "Borrowing arms must keep")
        self.source.write_text(loans.replace("issue(", "issue<f64>("))
        self.assert_rejected([VIVE, "check", self.source], "ref<f64>", "ref<f32>")

    def test_match_retains_the_owner_of_each_surviving_loan(self):
        source = """record Ticket<T> amount:T seal:owner
fn issue<T:integer>(n:T):Ticket<T> => Ticket(n,owner.from(word(n)))
fn amount<T>(t:&Ticket<T>):&T@t => &t.amount
pub fn caller(n:word):word
  price tax := match n
    0 => amount(issue(u8(17))), amount(issue(2))
    1 => amount(issue(.(n + 18))), amount(issue(3))
    _ => amount(issue(u8(7))), 4
  tax += 1
  return word(price) * 10 + tax
"""
        fn = self.export(source, [WORD], outputs=1)
        assert [observe(fn, n)[0] for n in range(3)] == [173, 194, 75]
        self.check_framed("sourceOwnership", "selectedExecution")
        outside = source.replace("  price tax :=", "  held:u8 := 7\n  price tax :=")
        mixed = outside.replace("amount(issue(u8(7)))", "&held")
        self.source.write_text(mixed)
        self.assert_rejected([VIVE, "check", self.source], "Bind the owners")
        ignored = mixed.replace("price tax :=", "_ tax :=").replace("word(price) * 10 + tax", "tax")
        self.source.write_text(ignored)
        self.assert_rejected([VIVE, "check", self.source], "S_TYPE: Discarded result 1", "Specify type arguments")
        pinned = ignored.replace("issue(.(n + 18))", "issue(u8(n + 18))")
        fn = self.export(pinned, [WORD], outputs=1)
        assert [observe(fn, n)[0] for n in range(3)] == [3, 4, 5]
        self.check_framed("sourceOwnership", "selectedExecution")

    def test_selected_loan_infers_the_named_constructor_field(self):
        fn = self.export("""record Item<T> mark:T data:owner
fn hold<T>(v:&T):&T@v => &v
fn field<T>(a:&owner,row:&Item<T>,first:bool):&owner@a|row
  if first then return &a
  return &row.data
pub fn caller(n:word):word
  r := if n == 0 then field(
    owner.from(5),Item(mark:true,data:owner.from(7)),false) else field(
    hold(owner.from(13)),hold(Item(false,owner.from(n))),n == 1)
  return r[0]
""", [WORD])
        assert observe(fn, 0)[0] == 7
        assert observe(fn, 1)[0] == 13
        assert observe(fn, 41)[0] == 41
        self.check_framed("sourceOwnership", "selectedExecution")

    def test_explicit_word_loan_keeps_both_lenders(self):
        source = """type Price = word
fn hold<T>(v:&T):&T@v => &v
pub fn caller(first:bool):word
  x := Price(5)
  y := 13
  loan := hold<word>(if first then &x else &y)
  saved:word := loan
  named := hold(Price(x))
  invoke hold<Price>(.(x), typed) ?
  encoded := hold(x.bits)
  x = 7
  return saved +% named +% typed +% encoded +% hold<word>(if first then .(first) else 2)
"""
        fn = self.export(source, [c.c_bool], outputs=1)
        assert observe(fn, True) == (21,)
        assert observe(fn, False) == (30,)
        self.check_framed("sourceProgram")
        late = source.replace("return saved", "return loan")
        for lender in ("x", "y"):
            self.source.write_text(late.replace("x = 7", f"{lender} = 7"))
            self.assert_rejected([VIVE, "check", self.source], "live read")
        joined = late.replace("hold<word>(if first then &x else &y)", "match word(first)\n    0 => &y\n    _ => &x")
        self.source.write_text(joined)
        self.assert_rejected([VIVE, "check", self.source], "Finish using 'loan'")

    def test_selected_record_loan_keeps_both_lenders(self):
        source = """record Row cell:word derive copy forget
type Loan<T> = &T
fn keep<T>(v:&T):&T@v => &v
pub fn caller(first:bool):word
  x := Row(5)
  y := Row(13)
  origin:Loan<Row> := &x
  a := if first then keep(&origin) else keep(&x)
  b := &y
  held := keep<Row>(if first then a else b)
  dup saved held
  x.cell = 7
  return saved.cell
"""
        fn = self.export(source, [c.c_bool])
        assert observe(fn, True)[0] == 5
        assert observe(fn, False)[0] == 13
        self.check_framed("sourceOwnership", "selectedExecution")
        late = source.replace("return saved.cell", "return held.cell")
        for place in ("x", "y"):
            self.source.write_text(late.replace("x.cell = 7", f"{place}.cell = 7"))
            self.assert_rejected([VIVE, "check", self.source], "live loan")
        choices = [f"keep<Row>(if first then {arms})" for arms in (
            "a else y", "y else a", "y else (if first then b else a)",
            "y else (if first then y else a)",
        )]
        choices.append("match word(first)\n    0 => y\n    _ => if first then a else y")
        for choice in choices:
            self.source.write_text(source.replace("keep<Row>(if first then a else b)", choice))
            self.assert_rejected([VIVE, "check", self.source], "&", "dup ")

    def test_selected_field_loan_keeps_each_backing_place(self):
        for selected in ("if flag then again(field(&box)) else &spare",
                         "match flag\n    true => again(field(&box))\n    false => &spare"):
            source = f"""record Box<T> item:T derive copy forget
fn field<T>(b:&Box<T>):&T@b => &b.item
fn again<T>(r:&T):&T@r => r
pub fn caller(flag:bool, start:u8):word
  box := Box(start)
  spare := u8(17)
  other := &spare
  selected := {selected}
  read := if flag then again(selected) else again(&other)
  dup saved read
  box.item = 1
  spare = 2
  return saved.bits +% box.item.bits +% spare.bits
"""
            fn = self.export(source, [c.c_bool, c.c_uint8])
            assert observe(fn, True, 255)[0] == 258
            assert observe(fn, False, 255)[0] == 20
            self.check_framed("sourceProgram", "sourceOwnership", "selectedExecution")
            for edit in ("box.item = 1", "spare = 2"):
                self.source.write_text(source.replace("  dup saved read", f"  {edit}\n  dup saved read"))
                self.assert_rejected([VIVE, "check", self.source], "live")

    def test_selected_aggregate_values_lend_their_earlier_contents(self):
        source = """record Row cell:word derive copy forget
fn bump(edit row:Row, edit xs:word[2], k:word):word
  row.cell = 7
  xs[1] = 23
  return k
fn item(row:&Row, xs:&word[2], k:word):&word@row|xs
  if k == 0 return &row.cell
  return &xs[k]
pub fn caller(change:bool, k:word):word
  row := Row(5)
  xs:word[2] := [13,21]
  r := if change then item(row,xs,bump(edit row,edit xs,k)) else item(&row,&xs,k)
  return row.cell *% 100 +% word(r)
"""
        fn = self.export(source, [c.c_bool, WORD])
        for change, field, element in ((True, 705, 721), (False, 505, 521)):
            assert observe(fn, change, 0)[0] == field
            assert observe(fn, change, 1)[0] == element
            assert not fn(change, 2, c.byref(WORD()), c.byref(WORD()), c.byref(WORD()))
        self.check_framed("sourceOwnership", "selectedExecution")
        self.source.write_text(source.replace("item(row,xs,", "item(&row,xs,"))
        self.assert_rejected([VIVE, "check", self.source], "live read span or reference")

    def test_selected_inputs_lend_the_value_read_before_an_edit(self):
        source = """fn advance(edit x:word):word
  x = x +% 1
  return x
fn first(a b:&word, stamp:word):&word@a|b => &a
fn hold(x:&word):&word@x => &x
pub fn caller(pick:bool, start:word):word
  n := start
  spare := 9
  other := &spare
  r := if pick then first(n,other,advance(edit n)) else hold(if n == 5 then first(other,other,0) else &n)
  return 10*n + word(r)
"""
        fn = self.export(source, [c.c_bool, WORD])
        assert observe(fn, True, 5)[0] == 65
        assert observe(fn, False, 5)[0] == 59
        assert observe(fn, False, 6)[0] == 66
        self.check_framed("sourceOwnership", "selectedExecution")
        self.source.write_text(source.replace("first(n,", "first(&n,"))
        self.assert_rejected([VIVE, "check", self.source], "live read span or reference")

    def test_specialization_preserves_discarded_reference_arms(self):
        fn = self.export("""fn checked<I:integer>(x:&I):&I@x
  guard x != 0
  return &x
pub fn caller(x:word, pick:bool):word
  n := 7
  right := &x
  unused := if pick then &n else checked(right)
  n = 11
  return n
""", [WORD, c.c_bool])
        assert observe(fn, 0, True)[0] == 11
        assert observe(fn, 1, False)[0] == 11
        assert not fn(0, False, c.byref(WORD()), c.byref(WORD()), c.byref(WORD()))
        self.check_framed("sourceProgram", "selectedLink")

    def test_forwarded_match_reads_both_lenders_and_keeps_refusal_results(self):
        fn = self.export("""proc pair(a:&u8, b:&u8, go:bool, left?:&u8@a, right?:&u8@b, rank?:word) ok(=,left:&u8@a,right:&u8@b,rank) err(=,rank)
  rank = 11
  guard go
  left = &a
  right = &b
pub fn caller(swap go:bool):word
  x := u8(7)
  y := u8(13)
  rank := 19
  on fail return rank
  x y rank = match swap
    true => pair(&y, &x, go)
    false => x, y, 23
  return x.bits *% 100 +% y.bits
""", [c.c_bool, c.c_bool], outputs=1)
        assert observe(fn, False, False)[0] == 713
        assert observe(fn, True, True)[0] == 1307
        assert observe(fn, True, False)[0] == 11
        self.check_framed("sourceProgram")

    def test_match_infers_fresh_record_and_array_fields_together(self):
        fn = self.export("""record Quote<T> amount:T derive copy forget
pub fn caller(n:word) -> price check:word
  x := u8(255)
  y := word(511)
  row items := match n
    0 | 1 => (if n == 0 then Quote(x +% 1) else Quote(y)), [x]
    _ => Quote(y), [y]
  return row.amount, items[0] +% 1
""", [WORD], outputs=2)
        assert observe(fn, 0) == (0, 256)
        assert observe(fn, 1) == (511, 256)
        assert observe(fn, 2) == (511, 512)
        self.check_framed("sourceProgram")

    def test_inferred_match_keeps_nested_record_loans_visible(self):
        source = """record Row x:u8 derive copy forget
pub fn caller(n:word):word
  v := Row(17)
  w := Row(47)
  q := &v
  saved:Row := match n
    0 => if n != 0 then w else q
    _ => w
  v.x = 19
  return word(saved.x)
"""
        fn = self.export(source, [WORD], outputs=1)
        assert observe(fn, 0)[0] == 17
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("saved:Row", "saved"))
        self.assert_rejected([VIVE, "check", self.source], "aggregate value and a shared loan")

    def test_match_uses_later_widths_for_open_operands(self):
        fn = self.export("""fn reply<A, B>(a:A, b:&B) -> first:A, second:&B@b
  return a, &b
pub fn caller(which n:word):word
  x := u8(7)
  y := u16(513)
  a b := match which
    0 => reply(.(n), &x)
    1 => 255 +% 1, y
    _ => u8(3), &x
  x = 2
  return word(a) *% 1000 +% word(b)
""", [WORD, WORD], outputs=1)
        assert observe(fn, 0, 21)[0] == 21007
        assert not fn(0, 256, c.byref(WORD()))
        assert observe(fn, 1, 256)[0] == 513
        assert observe(fn, 2, 256)[0] == 3007
        self.check_framed("sourceProgram")
        source = self.source.read_text()
        self.source.write_text(source.replace("u8(3)", "3"))
        self.assert_rejected([VIVE, "check", self.source], "needs an expected type or a typed peer")
        self.source.write_text(source.replace("255 +% 1, y", "255 +% 1, &y"))
        self.assert_rejected([VIVE, "check", self.source], "u8", "u16", "scalar type")

    def test_match_reads_the_full_width_of_nested_projected_loans(self):
        fn = self.export("""record Cell<T> amount:T derive copy forget
fn hold<T>(v:&T):&T@v => &v
fn charge<T:integer>(edit count:word,x:T):T
  count += 1
  return x +% 1
pub fn caller(k:word,q:bool,n:word):word
  a := Cell(u8(17))
  b := Cell(u16(513))
  count := 0
  on fail return 8888 + count
  saved:word := match k
    0 => &a.amount
    1 => charge(edit count,.(n))
    _ => if q then &hold(a).amount else &hold(b).amount
  b.amount = 2
  return 100000 * count + saved
""", [WORD, c.c_bool, WORD], outputs=1)
        assert observe(fn, 0, False, 65536) == (17,)
        assert observe(fn, 1, False, 65535) == (100000,)
        assert observe(fn, 1, False, 65536) == (8888,)
        assert observe(fn, 2, False, 65536) == (513,)
        self.check_framed("sourceProgram")

    def test_selected_width_precedes_publication_to_a_word(self):
        fn = self.export("""fn mark<T>(edit seen:word, x:T):T
  seen += 1
  return x
pub fn caller(which n:word):word
  slots := [word(6), word(8)]
  seen := 0
  on fail return seen +% slots[1]
  slots[mark(edit seen, 1)] = match which
    0 => mark(edit seen, .(n))
    _ => u8(3)
  return match which
    1 => 255 +% 1
    2 => u8(3)
    _ => return seen +% slots[1]
""", [WORD, WORD], outputs=1)
        assert observe(fn, 0, 25)[0] == 27
        assert observe(fn, 0, 300)[0] == 9
        assert observe(fn, 1, 300)[0] == 0
        self.check_framed("sourceProgram")

    def test_return_match_in_edit_selects_fields_by_result_name(self):
        fn = self.export("""record Bill amount paid:word derive copy forget
fn line(n:word) -> amount paid:word
  rows := [Bill(31,17)]
  edit rows[0] as row?
    return match n
      0 => ..row
      _ => u8(7),2
  return 99,99
pub fn caller(n:word):word
  a b := line(n)
  return a*100 + b
""", [WORD], outputs=1)
        assert observe(fn, 0)[0] == 3117
        assert observe(fn, 1)[0] == 702
        self.check_framed("sourceProgram")

    def test_boolean_peer_selects_the_worker_before_widening(self):
        source = """fn buy<T>(edit paid:word):T
  fail
fn bit(edit paid:word):bool
  paid += 7
  return true
fn digit(edit paid:word):word
  paid += 3
  return 2
bind buy<bool> bit
bind buy<word> digit
fn hold<T>(v:&T):&T@v => &v
fn tagged<T>(v:&T) -> value:&T@v, active:bool
  return &v,true
pub fn caller(select:word):word
  paid := 0
  if select >= 5
    score _ := match select
      5 => 0,buy(edit paid)
      _ => 1,(if select == 6 then hold(buy(edit paid)) else true)
    picked:word := match select
      5 => buy(edit paid)
      _ => if select == 6 then buy(edit paid) else true
    return score + 10 * picked + 100 * paid
  if select >= 3
    plain := match select
      3 => hold(buy(edit paid))
      _ => 1
    return word(plain) + 100 * paid
  first:word := match select
    0 => true
    _ => hold(buy(edit paid))
  flag := 0
  count := 0
  flag,count = match select
    0 => buy(edit paid),255 +% 1
    1 => false,true
    _ => tagged(buy(edit paid))
  return paid * 10000 + first * 1000 + flag * 100 + count
"""
        self.source.write_text(source)
        self.assert_rejected([VIVE, "check", self.source], "Discarded result 2", "Specify type arguments")
        fn = self.export(source.replace("5 => 0,buy(", "5 => 0,buy<bool>("), [WORD], outputs=1)
        assert observe(fn, 0)[0] == 71356
        assert observe(fn, 1)[0] == 71001
        assert observe(fn, 2)[0] == 141101
        assert observe(fn, 3)[0] == 302
        assert observe(fn, 4)[0] == 1
        assert [observe(fn, k)[0] for k in (5, 6, 7)] == [1410, 1411, 11]
        self.check_framed("sourceProgram")

    def test_overlapping_worker_outputs_share_the_supplied_width(self):
        fn = self.export("""fn left<T:integer>(n:T) -> first second:T last:u16
  return n,n +% 1,1
fn right<U:integer>(n:U) -> first:u8 second last:U
  return 2,n,n
pub fn caller(n:word):word
  on fail return 9000
  x y z := match n
    0 => right(.(n))
    _ => left(.(n))
  return word(x) +% word(y) +% word(z)
""", [WORD], outputs=1)
        assert observe(fn, 0)[0] == 2
        assert observe(fn, 255)[0] == 512
        assert observe(fn, 300)[0] == 602
        self.check_framed("sourceProgram")

    def test_declared_record_result_sets_the_scalar_worker_width(self):
        fn = self.export("""record Cell<T> item:T derive copy forget
fn paired<T:integer>(n:T) -> next:T row:Cell<T>
  return n +% 1, Cell(n)
fn choose(n:word) -> next:u16 row:Cell<u16>
  return match n
    0 => u8(1), Cell<u16>(2)
    _ => paired(.(n))
pub fn caller(n:word):word
  x y := choose(n)
  return word(x) + word(y.item)
""", [WORD], outputs=1)
        assert observe(fn, 0)[0] == 3
        assert observe(fn, 255)[0] == 511
        assert observe(fn, 300)[0] == 601
        self.check_framed("sourceProgram")

    def test_declared_loan_result_keeps_the_scalar_worker_width(self):
        fn = self.export("""fn issue<T>(src:&u8) -> amount:T row:&T@src
  fail
fn small(src:&u8) -> amount:u8 row:&u8@src
  return 1, src
bind issue<u8> small
fn choose(n:word,src:&u8) -> amount:word row:&u8@src
  return match n
    0 => word(9), src
    _ => issue(src)
pub fn caller(n:word):word
  byte := u8(7)
  x y := choose(n, &byte)
  return x + word(y)
""", [WORD], outputs=1)
        assert observe(fn, 0)[0] == 16
        assert observe(fn, 1)[0] == 8
        self.check_framed("sourceProgram")

    def test_forwarded_result_shares_its_inferred_width(self):
        fn = self.export("""fn next<T:integer>(n:T) -> first second:T
  return n,n +% 1
pub fn caller(n:word):word
  on fail return 999
  x y := match n
    0 => .(3),u8(7)
    _ => next(.(n))
  return word(x)*100 + word(y)
""", [WORD], outputs=1)
        assert observe(fn, 0)[0] == 307
        assert observe(fn, 255)[0] == 25500
        assert observe(fn, 300)[0] == 999
        self.check_framed("sourceProgram")

    def test_typed_match_forwards_at_the_peer_width_before_editing(self):
        fn = self.export("""fn issue<T:integer>(n:T,edit fee:word) -> price:T,count:T
  fee += 1
  return n +% 1, 13
fn quote(n:word,edit fee:word) -> price:word,count:word=700
  return match n
    2 => 1, 5
    0 => u8(7)
    _ => issue(.(n),edit fee)
pub fn caller(n:word):word
  fee := 0
  on fail return 9000 + fee
  value paid := quote(n,edit fee)
  return value + paid * 100 + fee
""", [WORD], outputs=1)
        assert observe(fn, 0)[0] == 70007
        assert observe(fn, 2)[0] == 501
        assert observe(fn, 255)[0] == 1301
        assert observe(fn, 300)[0] == 9000
        self.check_framed("sourceProgram")
        self.source.write_text(self.source.read_text().replace("2 => 1, 5", "2 => 256, 5"))
        self.assert_rejected([VIVE, "check", self.source], "'256' is outside u8")

    def test_match_combines_private_arguments_in_distinct_payload_scopes(self):
        (self.work / "seller.vive").write_text("""record Chip n:word derive copy forget
record Pin n:word derive copy forget
pub record Bundle<A,B> a:A b:B derive copy forget
pub fn chip():Chip => Chip(3)
pub fn pin():Pin => Pin(4)
pub fn show(b:Bundle<Chip,Pin>):word => 100 * b.a.n + b.b.n
""")
        fn = self.export("""import seller (Bundle,chip,pin,show)
variant Wish = Left x:word | Right y:word derive copy forget
pub fn caller(p:bool):word
  wish:Wish := if p then Left(7) else Right(2)
  v := match wish
    Left(n) => Bundle(chip(),.(n))
    Right(n) => Bundle(.(n),pin())
  return show(v)
""", [c.c_bool], outputs=1)
        assert observe(fn, True)[0] == 307
        assert observe(fn, False)[0] == 204
        self.check_framed("sourceProgram")

    def test_inferred_match_selects_loans_per_tuple_element(self):
        source = """fn issue<T>(x:T, y:&T, z:&T) -> first:T, second:&T@y, held:&T@z
  return x, &y, &z
fn stamp(edit x:u8):u8
  x = x + 34
  return 23
pub fn caller(which:word, start:u8):word
  x := [start]
  y := u8(17)
  z := u8(19)
  a := &x[0]
  b := &y
  loan := &z
  first second kept := match which
    0 => a, b, loan
    1 => a, stamp(edit x[0]), loan
    3 => issue(a, b, loan)
    _ => issue(u8(31), b, loan)
  x[0] = 1
  y = 2
  return first.bits +% 256 *% second.bits +% kept.bits
"""
        fn = self.export(source, [WORD, c.c_uint8], outputs=1)
        for key, left, right in ((0, 7, 17), (1, 7, 23), (2, 31, 17), (3, 7, 17)):
            assert observe(fn, key, 7)[0] == left + 256 * right + 19
        assert not fn(1, 222, c.byref(WORD()))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("  y = 2", "  z = 2"))
        self.assert_rejected([VIVE, "check", self.source], "live read span or reference")
        wider = source.replace("u8(17)", "u16(273)").replace("u8(19)", "u16(19)")
        fn = self.export(wider, [WORD, c.c_uint8], outputs=1)
        assert observe(fn, 3, 7) == (7 + 256 * 273 + 19,)
        self.check_framed("sourceProgram")

    def test_shared_value_retains_alias_arguments_through_a_choice(self):
        fn = self.export("""type Held<T> = &T
fn hold<T>(x:&T):&T@x => &x
fn id<T>(x:T):T => x
fn step<I:integer>(x:I, by:I):I => I(x) +% by
fn advance(x:Held<u8>) => step(hold(x), 1)
fn inspect(x:Held<u8>, y:Held<u8>, flag:bool) -> direct matched wide:word
  v := match y
    255 => x
    _ => 0
  return advance(x) +% 1, step(id(if flag then hold(x) else v), 1), step<word>(y, 1)
pub fn caller(n:u8, flag:bool) -> direct matched wide:word => inspect(&n, &n, flag)
""", [c.c_uint8, c.c_bool])
        assert observe(fn, 255, True) == (1, 0, 256)
        assert observe(fn, 254, False) == (0, 1, 255)
        self.check_framed("sourceProgram")

    def test_inferred_reference_result_retains_its_lender(self):
        source = """fn pick<T>(x:&u8):&T@x
  fail
fn same(x:&u8):&u8@x => &x
bind pick<u8> same
fn fee(v:&u8,n:u8):word => word(v) + n
fn bump(edit x:u8):u8
  x = x +% 1
  return x
pub fn caller(n:u8):word
  value := n
  return fee(u8(pick(&value)),bump(edit value))
"""
        fn = self.export(source, [c.c_uint8], outputs=1)
        assert observe(fn, 23) == (47,)
        self.check_framed("sourceProgram")
        for call in ("pick(&value)", "pick<u8>(&value)"):
            self.source.write_text(source.replace("u8(pick(&value))", call))
            self.assert_rejected([VIVE, "check", self.source], "live read span or reference")

    def test_returned_reference_supplies_its_scalar_precision(self):
        fn = self.export("""fn hold<T>(x:&T):&T@x => &x
fn step<I:integer>(x:I):I => x +% 1
fn second<T>(a b:T):T => b
fn read<F:float>(x:F):F => second(x, hold(&x))
pub fn caller(n:u8, x:f32) -> inferred wide raw:word
  return step(hold(&n)), step<word>(hold(&n)), read(x).bits
""", [c.c_uint8, c.c_uint32])
        assert observe(fn, 255, 0x7fa12345) == (0, 256, 0x7fa12345)
        self.check_framed("sourceProgram", "renderedWorker", "renderedExport")

    def test_scalar_elements_read_explicit_loans_before_edits(self):
        fn = self.export("""record Pair<T> a:T b:T derive copy forget
fn first<T>(a b:T):T => a
fn bump(edit x:u8):u8
  x = x +% 1
  return x
pub fn caller(n:u8) -> before shared after:word
  x := n
  items := [&x,bump(edit x)]
  pair := Pair(items[0],&x)
  prior := first(&x,bump(edit x))
  held := &x
  invoke first(held,n,old)?
  x = 7
  return pair.a.bits, pair.b.bits +% prior.bits, old.bits +% x.bits
""", [c.c_uint8])
        assert observe(fn, 254) == (254, 510, 7)
        self.check_framed("sourceProgram")

    def test_infer_shared_values_before_a_later_edit(self):
        fn = self.export("""fn pair<T>(val x:T, n:i16) -> value:T count:i16 => x, n
fn plus<I:integer>(a b:I):I => a +% b
fn tick(edit n:i8):i16
  n = n +% 1
  return n
fn collect<F:float>(x:&F, a:i8) -> selected:F total:i16
  n := a
  held := &n
  return pair(x, plus(held, tick(edit n)))
pub fn caller(x:f32, n:i8) -> bits amount:word
  a b := collect(&x, n)
  return a.bits, b.bits
""", [c.c_uint32, c.c_int8])
        assert observe(fn, 0x80000000, -128)[:2] == (0x80000000, WORD(-255).value)
        assert observe(fn, 0x7fa12345, 127)[:2] == (0x7fa12345, WORD(-1).value)
        self.check_framed("sourceProgram")

    def test_contextual_integer_width(self):
        fn = self.export("""fn first<T>(a b:T) -> value:T => a
pub fn caller(x k:u8) -> mask stride wrapped selected:word
  flipped := x ^ ~0
  step := 1 << k
  toggled := (&x) ^ (if k < 8 then .(step) else k == 8)
  return flipped, step, first(255 +% 1, x) + x, toggled
""", [c.c_uint8, c.c_uint8], outputs=4)
        assert observe(fn, 1, 7) == (254, 128, 1, 129)
        assert observe(fn, 1, 8) == (254, 256, 1, 0)
        self.check_framed()

    def test_numeric_choice_respects_the_workers_integer_bound(self):
        source = """fn pick<T:integer>(edit fee:word):T
  fail
fn byte(edit fee:word):u8
  fee += 7
  return 255
bind pick<u8> byte
pub fn caller(flag:bool) -> selected matched cost:word
  fee := 0
  a:u8 := if flag then true else pick(edit fee)
  b:u8 := match flag
    true => true
    false => pick(edit fee)
  return a, b, fee
"""
        fn = self.export(source, [c.c_bool], outputs=3)
        assert observe(fn, True) == (1, 1, 0)
        assert observe(fn, False) == (255, 255, 14)
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("a:u8 :=", "a :="))
        self.assert_rejected([VIVE, "check", self.source])
        for test in ("pick(edit fee) == flag", "flag == pick(edit fee)"):
            self.source.write_text(source.replace("if flag then true else pick(edit fee)", test))
            self.assert_rejected([VIVE, "check", self.source])

    def test_numeric_peer_selects_a_worker_with_independent_inputs(self):
        fn = self.export("""fn ask<T:integer>(edit fee:word,x:u8):T
  fail
fn byte(edit fee:word,x:u8):u8
  fee += 1
  return x
fn wide(edit fee:word,x:u8):word
  fee += 3
  return x
bind ask<u8> byte
bind ask<word> wide
pub fn caller(x:word) -> value cost:word
  fee := 0
  on fail return 999, fee
  flag := x != 0
  first:u8 := (flag +% flag +% flag +% ask(edit fee,u8(x))) +% 255
  second := ask(edit fee,.(x + 1)) ^ first
  third := max(second +% 0, ask(edit fee,u8(x)))
  left := flag ^ ask(edit fee,u8(x))
  right := ask(edit fee,.(x)) ^ flag
  guard left == right
  return third, fee
""", [WORD])
        assert observe(fn, 0)[:2] == (254, 9)
        assert observe(fn, 2)[:2] == (7, 9)
        assert observe(fn, 255)[:2] == (999, 1)
        assert observe(fn, 256)[:2] == (999, 0)
        self.check_framed("sourceProgram")
        body = self.source.read_text().replace("flag ^ ask(edit fee,u8(x))",
                                               "ask(edit fee,u8(x)) == ask(edit fee,.(x))")
        self.source.write_text(body)
        self.assert_rejected([VIVE, "check", self.source], "cannot infer")

    def test_generic_operand_takes_the_width_of_its_peer(self):
        fn = self.export("""fn next<T:integer>(edit cursor:u8, n:T):T
  cursor = id(2) + (cursor == 255)
  return n
fn id<T:integer>(x:T):T => x
fn prior<I:integer>(x:I):I => x +% id(~id(0))
pub fn caller(n:u8, delta:i8) -> checked wide wrapped:word
  cursor := n
  on fail return 1000 + word(cursor), 0, 0
  a := cursor + next(edit cursor, 1)
  b := n + id(u16(256))
  c := prior(delta)
  return a, b, c.bits
""", [c.c_uint8, c.c_int8])
        assert observe(fn, 254, -128) == (255, 510, 127)
        assert observe(fn, 255, -1) == (1003, 0, 0)
        self.check_framed("sourceEvaluation", "selectedLink")

    def test_shared_inputs_receive_a_predicate_and_a_rounded_decimal(self):
        fn = self.export("""fn sample<T:float>(pick:&bool, x:&T, y:T):T => if pick then x else y
pub fn caller(flag:bool):word
  value:f32 := sample(!flag,16777217.0,0.0)
  return value.bits
""", [c.c_bool])
        assert observe(fn, True)[0] == 0
        assert observe(fn, False)[0] == 0x4B800000
        self.check_framed("sourceEvaluation", "selectedExecution")

    def test_shared_input_lends_a_fresh_scalar_of_the_selected_type(self):
        fn = self.export("""fn hold<T>(x:&T):&T@x => &x
fn id<T>(x:T):T => x
fn ask<T>(edit paid:word):T
  fail
fn next_flag(edit paid:word):bool
  paid += 1
  return paid == 1
fn next_word(edit paid:word):word
  paid += 7
  return paid
bind ask<bool> next_flag
bind ask<word> next_word
pub fn caller(start:word) -> flag amount:word
  paid := start
  first:bool := id(hold(ask(edit paid)))
  second:word := hold(ask(edit paid))
  return word(first), second
""", [WORD])
        assert observe(fn, 0)[:2] == (1, 8)
        assert observe(fn, 1)[:2] == (0, 9)
        self.check_framed("sourceProgram")

    def test_shared_literal_takes_the_width_of_a_typed_peer(self):
        fn = self.export("""fn shared<T:integer>(a:&T, b:T):word => word(a +% b)
pub fn caller(x:u8):word => shared(2, x)
""", [c.c_uint8])
        assert observe(fn, 255)[0] == 1
        self.check_framed("sourceEvaluation", "nativeBounds")

    def test_declared_field_keeps_its_width_in_a_generic_result(self):
        source = """record Pair<K,V> value:K extra:V derive copy forget
fn make<T>(x:T):Pair<u16,T> => Pair(u16(7),x)
fn read<K,V>(r:Pair<K,V>):K => r.value
fn lend<K,V>(r:&Pair<K,V>):&K@r => &r.value
fn price<T>(x:T):word => 99
fn wide(x:u16):word => 1000 +% word(x)
bind price<u16> wide
pub fn caller(x:u8) -> value loan:word
  return price(read(make(1)) +% x), price(x +% lend(make(1)))
"""
        fn = self.export(source, [c.c_uint8], outputs=2)
        assert observe(fn, 255) == (1262, 1262)
        self.check_framed("sourceProgram")

    def test_integer_specialization_preserves_sibling_reads(self):
        fn = self.export("""record Pair<T> left right:T derive copy forget
fn total<T:integer>(n:T):word
  pair := Pair(n,n)
  pair.left = T(7)
  return word(pair.left) +% word(pair.right)
pub fn caller(n:u16):word => total(n)
""", [c.c_uint16], outputs=1)
        assert observe(fn, 65535) == (65542,)
        self.check_framed("selectedLink", "sourceProgram")

    def test_integer_call_uses_typed_inputs_before_the_destination(self):
        source = """type Number<T> = T
fn sum<T:integer>(a:Number<T>, b:T):T => a +% b
pub fn caller(x:u8, y:u16) -> narrow wide nested:word
  return sum(u8(x), 1), sum(x, y), sum(sum(u8(x), 1), y)
"""
        fn = self.export(source, [c.c_uint8, c.c_uint16])
        assert observe(fn, 255, 1) == (0, 256, 1)
        assert observe(fn, 4, 65535) == (5, 3, 4)
        self.check_framed()
        for bad in [source.replace("y:u16", "y:i16"),
                    "domain Byte = u8\n" + source.replace("x:u8", "x:Byte")]:
            self.source.write_text(bad)
            self.assert_rejected([VIVE, "check", self.source], "Convert the operands to one integer type")

    def test_trapping_numeric_checks(self):
        fn = self.export("""fn nonzero(x:word):word
  guard x != 0
  return x

pub fn caller [trap] (edit dst:mutbytes, x:word) -> wide next low:word
  on fail return 8, 9, 10
  dst[0] = 7
  y := nonzero(x) + 1
  z := u8(y)
  return y, word(z + 1), word(z +% 2)
""", [BYTE, c.c_size_t, WORD])
        dst = (c.c_uint8 * 1)()
        assert observe(fn, dst, 0, 253) == (8, 9, 10)
        assert observe(fn, dst, 1, 0) == (8, 9, 10)
        assert observe(fn, dst, 1, 253) == (254, 255, 0)
        for n in (254, 255, 2**64 - 1):
            self.assert_rejected([VIVE, "run", self.source, "caller", "hex:00", str(n)], "fault in procedure")
            dst[0] = 0
            outputs = [WORD(999) for _ in range(3)]
            assert not fn(dst, 1, n, *(c.byref(x) for x in outputs))
            assert dst[0] == 7 and all(x.value == 999 for x in outputs)
        self.check_framed()

    def test_selection_keeps_operand_width(self):
        fn = self.export("""fn read<T>(v:&T):T => v
pub fn caller(x:u8, cap:u16, keep:bool) -> small large chosen converted:word
  converted = read<u16>(max(.(cap) +% 255, x))
  small = max(x, 255) +% 1
  large = min(x, cap) +% 255
  chosen = if keep then x else 255 +% 1
""", [c.c_uint8, c.c_uint16, c.c_bool], outputs=4)
        assert observe(fn, 1, 2, True) == (0, 256, 1, 1)
        assert observe(fn, 1, 0, False) == (0, 255, 0, 255)
        self.check_framed()

    def test_bounds_and_layout_keep_their_widths(self):
        fn = self.export("""type Byte = u8
fn upper<T:integer>():T => T.max +% 1
pub fn caller(x:u8) -> row wide sign:word
  static k := Byte.max +% 1
  return k, upper<Byte>() +% x +% Byte.bit_width, i8.min.high
""", [c.c_uint8])
        assert observe(fn, 255) == (0, 263, 8)
        self.check_framed()
        self.source.write_text("pub fn caller():u8 => word.min +% u8.bit_width\n")
        self.assert_rejected([VIVE, "check", self.source], "requires word")

    def test_anonymous_conversion_needs_a_peer_for_the_same_parameter(self):
        source = """record Pair<A,B> low:A high:B derive copy forget
fn twice<T>(x:T):Pair<T,T> => Pair(x,x)
fn apart<T,U>(x:T,y:U):Pair<T,U> => Pair(x,y)
fn pick<T>(a b:T):T => a
pub fn caller(n:i64,p:bool):word
  a := if p then twice(.(n) +% 0) else Pair(1,u8(1))
  b := if p then apart(word(n) >> u16(0),1) else Pair(1,u8(1))
  c := pick((if p then .(n) else 0), word(1))
  return (a.low +% 255).bits +% (b.low +% 255).bits +% c
"""
        fn = self.export(source, [c.c_int64, c.c_bool], outputs=1)
        assert observe(fn, 2, True) == (260,)
        assert observe(fn, -1, False) == (256,)
        assert not fn(256, True, c.byref(WORD()))
        self.check_framed()
        self.source.write_text(source.replace("word(n)", ".(n)"))
        self.assert_rejected([VIVE, "check", self.source], "expected type")

    def test_boolean_input_selects_a_worker_before_result_conversion(self):
        fn = self.export("""fn fee<T>(x:T):T => x
fn flip(x:bool):bool => !x
fn adjust(x:word):word => x +% 37
bind fee<bool> flip
bind fee<word> adjust
fn same(x:bool):bool => x
fn waiting<T>():T
  fail
fn yes():bool => true
bind waiting<bool> yes
fn first<T>(a b:T):T => fee<T>(a)
pub fn caller(p:bool) -> a b c d e f g h i j k:word
  converted:u8 := first(.(6),p)
  both:word := first(!p, same(p))
  shifted := first((if p then waiting() else same(p)) << 1, p)
  supplied := word(if p then same(p) else waiting())
  checked := word(if p then same(p) else -1 + 3)
  chosen := fee(if p then same(p) else 255 +% 1)
  return word(fee(same(p))), fee(word(same(p))), first(same(p), word(1)), fee(word(p) in [1]), chosen, supplied, checked, both, fee(max(p, false)), shifted, converted
""", [c.c_bool], outputs=11)
        assert observe(fn, False) == (1, 37, 37, 1, 293, 1, 2, 0, 37, 37, 6)
        assert observe(fn, True) == (0, 38, 38, 0, 38, 1, 1, 1, 38, 39, 6)
        self.check_framed()
        body = self.source.read_text()
        for expr in ("first(.(6),p)", "(if p then p else fee(.(6))) +% 0"):
            self.source.write_text(body.replace("converted:u8 := first(.(6),p)", "converted := " + expr))
            self.assert_rejected([VIVE, "check", self.source], "needs an expected")
        self.source.write_text(body.replace("word(1)", "1"))
        self.assert_rejected([VIVE, "check", self.source], "bool")
        self.source.write_text(self.source.read_text().replace("first(same(p), 1)", "first<bool>(same(p), 0x1)"))
        self.assert_rejected([VIVE, "check", self.source], "true or false")

    def test_comparisons_select_a_worker_from_the_other_operand(self):
        fn = self.export("""type Flag = bool
type Value<T> = T
fn next<T>(edit n:word):Value<T>
  fail
fn flag(edit n:word):bool
  n = n *% 10 +% 1
  return true
fn amount(edit n:word):word
  before := n
  n = n *% 10 +% 2
  return before
bind next<bool> flag
bind next<word> amount
pub fn caller(p:Flag):word
  n := 0
  ref := &p
  guard next(edit n) >= ref
  if p != next(edit n)
    return n
  if n == next(edit n)
    return n
  fail
""", [c.c_bool], outputs=1)
        assert observe(fn, False) == (11,)
        assert observe(fn, True) == (112,)
        self.check_framed()

    def test_numeric_expression_supplies_a_worker_width_beside_a_predicate(self):
        source = """record Quote<T> amount:T derive copy forget
fn id<T>(v:T):T => v
fn bill<T>(v cue:T):word => 99
fn charge(v cue:word):word => v +% 7
bind bill<word> charge
pub fn caller(p:bool) -> sum mixed selected inverted field grouped folded:word
  quoted := bill(Quote(if p then 255 +% 1 else p).amount, p)
  line := bill((if p then Quote(p) else Quote(255 +% 1)).amount, p)
  nested := bill(~(if p then p else 1 +% 2), p)
  return bill(id(255) +% id(1), p), bill(p +% 1, p), bill(if p then 255 +% 1 else p, p), bill(~id(1), p), quoted, line, nested
"""
        fn = self.export(source, [c.c_bool], outputs=7)
        assert observe(fn, True) == (263, 9, 263, 5, 263, 8, 5)
        assert observe(fn, False) == (263, 8, 7, 5, 7, 263, 3)
        self.check_framed()
        for call in ("bill(p +% 1, .(7))", "bill(p +% .(7), p)"):
            self.source.write_text(source.replace("bill(p +% 1, p)", call))
            self.assert_rejected([VIVE, "check", self.source], "needs an expected")

    def test_a_fresh_predicate_uses_integer_storage_from_the_same_call(self):
        fn = self.export("""record Pair<A,B> front:A back:B derive copy forget
fn pick<T,U>(a:Pair<T,U>, other:T[1]):T => a.front
fn lend<T,U>(a:Pair<T,U>, peer:&T[1]):&T@peer => &peer[0]
fn first<T>(a:Pair<T,T>):T => a.front
fn fee<T>(v:T):word => 0
fn priced(x:word):word => x +% 37
bind fee<word> priced
pub fn caller(p:bool) -> across within lent:word
  peer := [word(1)]
  return fee(pick(Pair(p,1),[word(1)])), fee(first(Pair(p,word(1)))), fee(lend(Pair(p,p),peer))
""", [c.c_bool], outputs=3)
        assert observe(fn, False) == (37, 37, 38)
        assert observe(fn, True) == (38, 38, 38)
        self.check_framed("sourceProgram")

    def test_borrowing_a_predicate_keeps_the_boolean_worker(self):
        fn = self.export("""fn fee<T>(x:&T):T => x
fn paid(x:&word):word => 37
bind fee<word> paid
pub fn caller(n:word) -> equal member cast:word
  return fee(n == 0), fee(n in [1]), fee(word(n == 0))
""", [WORD])
        assert observe(fn, 0) == (1, 0, 37)
        assert observe(fn, 1) == (0, 1, 37)
        self.check_framed("sourceProgram")

    def test_boolean_values_take_the_integer_peer_width(self):
        fn = self.export("""type Flag = bool
fn next(x:&Flag):i8 => i8(127) +% x
pub fn caller(on:Flag) -> narrow delta first total:word
  static offset := i64(3) *% (-128 + true)
  n := u8(255) +% (on == true)
  d := next(&on) - offset
  let small:u8
  small = min(on, 2)
  sum := 255 +% (n == .(word(!on)))
  return n, word(d), small, sum

""", [c.c_bool], outputs=4)
        assert observe(fn, False) == (255, 508, 0, 255)
        assert observe(fn, True) == (0, 253, 1, 256)
        self.check_framed()

    def test_a_static_predicate_uses_the_integer_peer_width(self):
        fn = self.export("""fn fee<T>(value cue:T):word => 99
fn small(value cue:u8):word => 11 + word(value)
fn large(value cue:word):word => 33 + value
bind fee<u8> small
bind fee<word> large
pub fn caller(on:bool) -> expanded current stored:word
  static key := min(true +% 255, u8(7))
  static prior := true + 1
  return fee(key,1), fee(min(on +% 255,u8(7)),1), fee(prior,u8(1))
""", [c.c_bool], outputs=3)
        assert observe(fn, True) == (11, 11, 35)
        assert observe(fn, False) == (11, 18, 35)
        self.check_framed()

    def test_intrinsic_match_arm_supplies_its_result_width(self):
        fn = self.export("""fn pick<T:integer>(edit fee:word):T
  fee = T.bit_width
  return T(17)
pub fn caller(k:word) -> value paid:word
  n := 0
  v:word := match k
    0 => pick(edit n)
    1 => clz(u8(3))
    _ => u8(7)
  return v,n
""", [WORD], outputs=2)
        assert [observe(fn, k) for k in range(3)] == [(17, 64), (62, 0), (7, 0)]
        self.check_framed()

    def test_match_predicate_and_disjoint_range_need_a_common_type(self):
        for choice in ("match n\n    1 => flag\n    2 => level\n    _ => u8(3)",
                       "match n == 0\n    false => if n == 2 then level else (if flag then flag else level)\n"
                       "    true => u8(3)",
                       "if n == 0 then u8(3) else (if flag then &flag else &level)"):
            source = f"""type Level = range<3,7,u8>
pub fn caller(n:word):word
  flag := n == 1
  level:Level := 7
  v := {choice}
  return word(v)
"""
            fn = self.export(source, [WORD], outputs=1)
            assert [observe(fn, n)[0] for n in range(3)] == [3, 1, 7]
            self.check_framed()
            self.source.write_text(source.replace("u8(3)", "3"))
            self.assert_rejected([VIVE, "check", self.source], "bool")

    def test_choices_and_interval_operands_keep_a_predicate_width_open(self):
        fn = self.export("""pub fn caller(on:bool) -> chosen inverse matched expanded:word
  static key := (true <<% 8) in u8(1)..=u8(1)
  return (if on then true else 255 +% 1) +% u8(1), (~(on +% 255)) +% u8(1), (on <<% 8) in u8(1)..=u8(1), key
""", [c.c_bool], outputs=4)
        assert observe(fn, True) == (2, 0, 1, 1)
        assert observe(fn, False) == (1, 1, 0, 1)
        self.check_framed()

    def test_an_independent_tag_leaves_the_worker_result_open(self):
        fn = self.export("""record Row<A,B> amount:A tag:B derive copy forget
fn first<A,B>(row:Row<A,B>):A => row.amount
fn tick<T:integer>(edit paid:word):T
  paid += 7
  return 255
fn byte(edit paid:word):u8
  paid += 3
  return 255
bind tick<u8> byte
pub fn caller(active:bool,n:u8) -> value fee:word
  paid := word(0)
  sum := if active then first(Row(tick(edit paid),u16(7))) +% 1 else n
  return sum, paid
""", [c.c_bool, c.c_uint8], outputs=2)
        assert observe(fn, True, 1) == (0, 3)
        assert observe(fn, False, 255) == (255, 0)
        self.check_framed()

    def test_a_typed_endpoint_selects_the_worker_before_an_edit(self):
        text = """fn issue<T>(edit paid:word, value:T):T => value
fn byte_fee(edit paid:word, value:u8):u8
  paid += 1
  return value
bind issue<u8> byte_fee
pub fn caller(active:bool,n:word) -> hit price:word
  paid := word(0)
  on fail return 2 paid
  found := (if active then issue(edit paid,.(n)) +% 2 else 0) in 1..=u8(7)
  return found,paid
"""
        fn = self.export(text, [c.c_bool, WORD], outputs=2)
        assert observe(fn, True, 255) == (1, 1)
        assert observe(fn, True, 300) == (2, 0)
        assert observe(fn, False, 300) == (0, 0)
        self.check_framed()
        for limits in ("1..=7", "[u8(7)]"):
            self.source.write_text(text.replace("1..=u8(7)", limits))
            self.assert_rejected([VIVE, "check", self.source], "needs an expected")

    def test_two_interval_peers_supply_one_width(self):
        fn = self.export("""fn issue<T>(edit paid:word, n:T):T => n
fn charge(edit paid:word,n:u16):u16
  paid += 1
  return n
bind issue<u16> charge
pub fn caller(on:bool) -> hit price same signed:word
  paid := word(0)
  static within := u8(1) in (1 <<% 8)..=word(1)
  picked := issue(edit paid,on <<% 8) in u8(0)..=u16(1)
  inside := i8(1) in -256..=i16(1)
  return picked,paid,within,inside
""", [c.c_bool], outputs=4)
        assert observe(fn, True) == (0, 1, 0, 1)
        assert observe(fn, False) == (1, 1, 0, 1)
        self.check_framed()

    def test_interval_resolves_an_independent_worker_result(self):
        text = """fn ask<T>(edit paid:word, x:u8):T
  fail
fn quote(edit paid:word, x:u8):word
  paid += 1
  return word(x)
bind ask<word> quote
pub fn caller(n:word) -> hit price:word
  paid := word(0)
  on fail return 2,paid
  found := ask(edit paid,u8(n)) in 0..=word(7)
  reversed := (~ask(edit paid,.(n))) in ~word(7)..=~word(0)
  guard found == reversed
  return found,paid
"""
        fn = self.export(text, [WORD], outputs=2)
        assert observe(fn, 3) == (1, 2)
        assert observe(fn, 8) == (0, 2)
        assert observe(fn, 300) == (2, 0)
        self.check_framed()
        self.source.write_text(text.replace("u8(n)", ".(n)").replace("word(7)", "7"))
        self.assert_rejected([VIVE, "check", self.source], "cannot infer")

    def test_interval_values_have_their_own_width(self):
        text = """type Positive = range<1,127,i8>
pub fn caller(on:bool) -> matched total valid small:word
  static start := u8(255) +% (-1 in -2..=1)
  x := word((-1 + 2) + on)
  accepted := word(Positive(true) in Positive.min..=Positive.max).bits[0]
  return start + ((on == true) in -1..=0), x, accepted, u8(if on then on else -1 + 4).bits
"""
        fn = self.export(text, [c.c_bool], outputs=4)
        assert observe(fn, False) == (1, 1, 1, 3)
        assert observe(fn, True) == (0, 2, 1, 1)
        self.check_framed()
        self.source.write_text(text.replace("Positive(true)", "true"))
        self.assert_rejected([VIVE, "check", self.source], "has type bool")
        self.source.write_text(text.replace("word(Positive", "(Positive"))
        self.assert_rejected([VIVE, "check", self.source], "Convert bool to word")

    def test_value_operations_survive_new_declarations(self):
        fn = self.export("""fn sizeof<T:integer>():word => 19
fn max(a b:word):word => 123
fragment Sum(place total, n, syntax operations)
  static for op in operations
    total +%= op(n,4)
pub fn caller(n:word) -> best sum difference:word
  total := 0
  expand Sum(total, n, [max, `max`])
  return max(n,4), total, `sizeof`<u16>() - sizeof<u16>()
""", [WORD])
        assert observe(fn, 17) == (17, 140, 17)
        self.check_framed()
        self.source.write_text("pub fn caller(n:word):word => `max`(n,4)")
        self.assert_rejected([VIVE, "check", self.source], "unknown procedure 'max'")

    def test_literal_extrema_take_the_peer_width(self):
        fn = self.export("""fn max(a b:word):word => a + b + 256
pub fn caller(x:u8) -> least low wide peak:word
  a := min(255 +% 1, 2, x)
  y := x +% min(255 +% 1, 2)
  z := max(255 +% 1, u8(1), [1][0], (if x == 1 then 0 else .(x) +% 1)).bits
  return a, y +% 255, x +% `max`(1, 2), z
""", [c.c_uint8], outputs=4)
        assert observe(fn, 1) == (0, 0, 260, 1)
        assert observe(fn, 255) == (0, 254, 514, 256)
        self.check_framed()

    def test_signed_extremum_before_word_conversion(self):
        fn = self.export("""fn choose<T>(a b:T):T => a
pub fn caller():word => word(choose(max(255 +% 1, -1), -1 +% 2))
""", [], outputs=1)
        assert observe(fn) == (256,)
        self.check_framed("sourceProgram")

    def test_fragment_extrema_keep_their_defining_scope(self):
        (self.work / "ops.vive").write_text("""pub fragment Pick(place dst, x, syntax combine)
  dst = x +% min(255 +% 1, 2, max(0, 1, 3)) +% combine(1, 2, 3)
""")
        fn = self.export("""import ops (Pick)
fn min(a b c:word):word => a + b + c + 256
pub fn caller(x:u8) -> combined direct small:word
  max := fn(a b c:word) => a + b + c
  y := 0
  expand Pick(y, x, `min`)
  return y, `min`(1, 2, 3), `max`(1, 2, 3)
""", [c.c_uint8])
        assert observe(fn, 1) == (263, 262, 6)
        assert observe(fn, 255) == (517, 262, 6)
        self.check_framed()

    def test_static_binding_keeps_the_callers_integer_type(self):
        (self.work / "ops.vive").write_text("""pub domain Ticket = u8
pub fragment Next(place dst, syntax T)
  static n := T(255) +% 1
  dst = word(n)
""")
        fn = self.export("""import ops as p
domain Ticket = u16
pub fn caller() -> local imported builtin:word
  expand p.Next(local, Ticket)
  expand p.Next(imported, p.Ticket)
  expand p.Next(builtin, u16)
""", [])
        assert observe(fn) == (256, 0, 256)
        self.check_framed()

    def test_local_functions_leave_fragment_operations_intact(self):
        fn = self.export("""codes Bit = Busy=3
fragment Bits(place dst)
  dst = ctz(maskof(Bit Busy)) + static(sqrt(4.0)).bits
pub fn caller() -> bits count root:word
  ctz := fn(n:word) => n + 10
  sqrt := fn(n:word) => n + 20
  let x:word
  expand Bits x
  return x, `ctz`(1), `sqrt`(1)
""", [])
        assert observe(fn) == (0x4000000000000003, 11, 21)
        self.check_framed()

    def test_quotes_distinguish_constructors_from_word_operations(self):
        (self.work / "bits.vive").write_text("""pub record Choice n:word derive copy forget
pub fragment Rank(place result)
  result = clz(1) + min(4, 7)
""")
        fn = self.export("""import bits (Choice as min, Rank)
type clz = u8
pub fn caller(x:word) -> built scalar field:word
  n := 0
  expand Rank n
  value := `min`(x)
  return n, `clz`(x), value.n
""", [WORD])
        assert observe(fn, 7) == (67, 7, 7)
        self.check_framed()

    def test_fragment_constructor_and_caller_worker_can_share_a_name(self):
        (self.work / "reader.vive").write_text("""type Byte = u8
record Cell payload:word derive copy forget
pub fragment Read(place dst, syntax worker)
  row := Cell(Byte(7))
  dst = row.payload + worker(10)
""")
        fn = self.export("""import reader (Read)
pub fn caller() -> scoped direct other:word
  Byte := fn(n:word) => n + 100
  Cell := fn(n:word) => n + 200
  total := 0
  expand Read(total, Cell)
  return total, Byte(7), Cell(8)
""", [])
        assert observe(fn) == (217, 107, 208)
        self.check_framed()

    def test_nested_worker_keeps_its_arithmetic_width(self):
        fn = self.export("""codes Fee = A=0
fn byte(edit paid:word, x:u8):u8
  paid += 1
  return x
fn buy<T:integer>(x:T):word => 19 + word(x)
fn low(x:u8):word => 7 + word(x)
bind buy<u8> low
fn id<T>(x:T):T => x
fn hold<T>(x:&T):&T@x => &x
pub fn caller(n:word) -> a b c held charged:word
  paid := word(0)
  on fail return 99, 99, 99, 99, paid
  direct := buy(byte(edit paid, .(n)) +% "A".len)
  named := buy(byte(edit paid, u8(n)) +% "A".len)
  mask := buy(id(maskof(Fee,A) +% byte(edit paid, .(n))))
  lent := buy(hold(byte(edit paid, .(n))))
  return direct, named, mask, lent, paid
""", [WORD], outputs=5)
        assert observe(fn, 255) == (275, 275, 7, 262, 4)
        assert observe(fn, 256) == (99, 99, 99, 99, 0)
        self.check_framed("sourceProgram")

    def test_binary_literals_in_expressions_and_defaults(self):
        fn = self.export("""fn negative(n:i8=-0b10):word => n.bits
pub fn caller(b:u8) -> wrapped:word signed:word defaulted:word=0b10
  return max(b,0b1111_1111) +% 1, negative()
""", [c.c_uint8])
        assert observe(fn, 7) == (0, WORD(-2).value, 2)
        self.check_framed()

    def test_binary_code_values_and_type_bounds(self):
        fn = self.export("""codes Width = Byte=0b11
codes Page columns size:u8
  Small 0b1_100
type Span = range<-0b10,0x3,i8>
pub fn caller() -> mask:word size:word lower:word
  return maskof(Width Byte), Page::Small.size, Span.min.bits
""", [])
        assert observe(fn) == (8, 12, WORD(-2).value)
        self.check_framed()

    def test_explicit_width_of_unconditional_masks(self):
        fn = self.export("""codes Flags = Low=0
fn amount<T:integer>(x:T):word => T.bit_width + word(x)
pub fn caller(n:u8) -> wide narrow:word
  return amount(n +% word(maskof(Flags, Low))), amount(n +% u8(maskof(Flags)))
""", [c.c_uint8], outputs=2)
        assert observe(fn, 255) == (320, 8)
        self.check_framed("sourceProgram")

    def test_conditional_mask_width_in_worker_arguments(self):
        fn = self.export("""codes Flags = Low=0
fn amount<T:integer>(x:T):word => word(x)
pub fn caller(on:bool) -> wide narrow folded saved:word
  static sum := u8(255) +% maskof(Flags,Low:true)
  static bits := maskof(Flags,Low:true)
  x := amount(u8(255) +% maskof(Flags,Low:on))
  y := amount(u8(255) +% u8(maskof(Flags,Low:on)))
  return x,y,amount(sum),amount(u8(255) +% bits)
""", [c.c_bool], outputs=4)
        assert observe(fn, True) == (256, 0, 256, 256)
        assert observe(fn, False) == (255, 255, 256, 256)
        self.check_framed()

    def test_binary_layout_parameters(self):
        fn = self.export("""packed Header tag:u8[0b10]
record Row repr C align 0b1000 tag:u8 derive copy forget
pub fn caller(src:Header) -> tag alignment limit:word
  return range<0,0b111,u8>(src.tag), alignof<Row>(), range<0,0b111,u8>.max
""", [BYTE, c.c_size_t])
        assert observe(fn, (c.c_uint8 * 3)(4, 5, 6), 3) == (6, 8, 7)
        self.check_framed()

    def test_independently_typed_shift_count(self):
        source = """pub fn caller(x:i8,k:word) -> masked wide accepted:word
  on fail return 0 0 0
  small := x >>% k
  large := k <<% x
  return small.bits large 1
"""
        fn = self.export(source, [c.c_int8, WORD])
        assert observe(fn, -128, 9) == (WORD(-64).value, 9, 1)
        assert observe(fn, 7, 256) == (7, 32768, 1)
        self.check_framed()
        fn = self.export(source.replace(">>%", ">>"), [c.c_int8, WORD])
        assert observe(fn, -128, 1) == (WORD(-64).value, 1, 1)
        assert observe(fn, 7, 256) == (0, 0, 0)

        fn = self.export("""pub type Span = range<16,32,u8>
pub fn caller(x:Span,k:word) -> result original accepted:word
  on fail return 0 0 0
  small := x >> k
  return small.bits x.bits 1
""", [c.c_uint8, WORD])
        assert observe(fn, 32, 1) == (16, 32, 1)
        assert observe(fn, 32, 2) == (0, 0, 0)
        self.check_framed()

    def test_unary_shift_count_needs_its_own_width(self):
        source = """fn step<T>(edit calls:word,v:T):T
  calls += 1
  return v
pub fn caller(n:word,p:bool):word
  calls := word(0)
  on fail return 400 +% calls
"""
        for op, active, skipped in (("~", 3, 1 << 62), ("-", 401, 400)):
            fn = self.export(source + f"""  k:u8 := {op}(if p then p else step(edit calls,.(n)))
  return (1 <<% k) +% calls
""", [WORD, c.c_bool], outputs=1)
            assert observe(fn, 254, False) == (active,)
            assert observe(fn, 300, True) == (skipped,)
            assert observe(fn, 300, False) == (400,)
            self.check_framed("sourceProgram")
            self.source.write_text(source + f"  return 1 <<% {op}step(edit calls,.(n))\n")
            self.assert_rejected([VIVE, "check", self.source], "needs an expected")

    def test_wide_literal_counts_preserve_masking_and_refusal(self):
        fn = self.export("""pub fn caller(x:i8,y:u8) -> signed small accepted:word
  a := x >>% 255
  b := y <<% 0x101
  on fail return a.bits b.bits 0
  n := y >> 256
  return a.bits n.bits 1
""", [c.c_int8, c.c_uint8])
        assert observe(fn, -6, 129) == (WORD(-1).value, 2, 0)
        self.check_framed()

    def test_shift_update_reads_data_before_the_count_edits_it(self):
        fn = self.export("""fn count(edit x:u8,k:word):word
  x += 1
  return k
pub fn caller(seed:u8,k:word) -> updated original accepted:word
  x := seed
  on fail return x.bits seed.bits 0
  x >>= count(edit x,k)
  return x.bits seed.bits 1
""", [c.c_uint8, WORD])
        assert observe(fn, 127, 1) == (63, 127, 1)
        assert observe(fn, 127, 256) == (128, 127, 0)
        self.check_framed()

    def test_preserve_word_conversion(self):
        source = """fn checked(n:i16):i32 => i32(word(n))
pub fn caller(n:i16) -> input value accepted:word
  on fail return n.bits 0 0
  x := checked(n)
  return n.bits x.bits 1
"""
        fn = self.export(source, [c.c_int16])
        assert observe(fn, -1) == (WORD(-1).value, 0, 0)
        assert observe(fn, 32767) == (32767, 32767, 1)
        self.check_framed()
        self.source.write_text(source.replace("i32(word(n))", "word(n)"))
        self.assert_rejected([VIVE, "check", self.source], "expects i32", "i32(word(n))")

    def test_descriptor_stride_keeps_word_width_in_a_conversion(self):
        fn = self.export("""record Row stride:u8 derive copy forget
fn measure<T:integer>(src:bytes):T => .(word(src.stride))
pub fn caller(n:u8) -> octets field:word
  row := Row(n)
  return measure<u8>(b"AA"), row.stride +% 1
""", [c.c_uint8], outputs=2)
        assert observe(fn, 255) == (1, 0)
        self.check_framed("sourceProgram")

    def test_typed_word_literals(self):
        fn = self.export("""type Word = i16
pub fn caller(n:i32, v:u8) -> total byte wide:word
  sum := Word(1) +% n
  low := 1 +% v
  high := word(1) +% v
  return sum.bits low.bits high
""", [c.c_int32, c.c_uint8])
        assert observe(fn, 65535, 255) == (65536, 0, 256)
        self.check_framed()

    def test_word_alias_read_before_edit(self):
        fn = self.export("""record Word value:word derive forget
type Count = word
fn tick(edit state:word):word
  state += 1
  return state
pub fn caller(n:word) -> sum original current:word
  w := Word(n)
  state := w.value
  return Count(state) + tick(edit state), w.value, state
""", [WORD])
        assert observe(fn, 4) == (9, 4, 5)
        self.check_framed()

    def test_integer_choices(self):
        fn = self.export("""fn first<T>(value cue:T) -> r:T => value
fn hold<I:integer>(x:&I):&I => x
pub fn caller(flag:word) -> wide small ok:word
  mask:u32 := if flag != 0 then u32.max else 0
  zero:u8 := 0
  cue := first(hold(.(flag)), zero)
  x := first(if cue != 0 then 255 else 7, zero)
  on fail return mask.bits, x.bits, 0
  y:u8 := if flag != 0 then x else x / zero
  return mask.bits, y.bits, first(if flag != 2 then 1 else .(i16(-1)), flag)
""", [WORD])
        assert observe(fn, 1) == (0xffffffff, 255, 1)
        assert observe(fn, 0) == (0, 7, 0)
        assert observe(fn, 2) == (0xffffffff, 255, 0)
        assert not fn(256, WORD(), WORD(), WORD())
        self.check_framed()

    def test_integer_choice_reads_incomparable_ranges_into_a_declared_slot(self):
        fn = self.export("""type Low = range<0,31,u8>
type High = range<16,99,u8>
fn takeValue<T:integer>(edit n:word,v:u16):T
  n += 1
  return T(v)
fn wideValue(edit n:word,v:u16):u16
  n += 3
  return v
bind takeValue<u16> wideValue
pub fn caller(k:word) -> pair selected mixed opposite fee:word
  a := Low(19)
  b := High(91)
  p := true
  n := 0
  x:u8 := if k == 0 then &a else &b
  y:u16 := if k == 0 then &b else (if k == 1 then &p else takeValue(edit n, .(k)))
  z:u16 := match k
    0 => &b
    _ => if k == 1 then &p else takeValue(edit n, .(k))
  w:u16 := match k
    0 => takeValue(edit n, .(25))
    _ => if k == 1 then &a else &b
  a = Low(3)
  b = High(18)
  return x.bits, y.bits, z.bits, w.bits, n
""", [WORD], outputs=5)
        assert observe(fn, 0) == (19, 91, 91, 25, 3)
        assert observe(fn, 1) == (91, 1, 1, 19, 0)
        assert observe(fn, 300) == (91, 300, 300, 91, 6)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_nested_predicate_rules_out_a_narrow_match_worker(self):
        fn = self.export("""type Band = range<1,31,u8>
fn quote<T:integer>(edit paid:word,v:T) -> a b:T
  paid += T.bit_width
  return v,v
pub fn caller(k input:word):word
  r := Band(17)
  paid := 0
  let a b:word
  a b = match k
    0 => quote(edit paid,.(input))
    _ => r,(if k == 1 then r else (if input == 1 then true else 17))
  return paid * 1000 + a + b
""", [WORD, WORD], outputs=1)
        assert observe(fn, 0, 300) == (64600,)
        assert observe(fn, 2, 1) == (18,)
        self.check_framed("sourceProgram")

    def test_static_choice_keeps_the_refined_domain(self):
        source = """type Band = range<20,40,u8>
pub fn caller():word
  static lower := Band(21) == (if true then 1 else 21)
  return lower
"""
        fn = self.export(source.replace("Band(21)", "u8(Band(21))"), [])
        assert observe(fn)[0] == 0
        dormant = source.replace("if true", "if false")
        assert observe(self.export(dormant, []))[0] == 1
        self.source.write_text(dormant.replace("static lower", "lower"))
        self.assert_rejected([VIVE, "check", self.source], "'1' is outside")
        self.source.write_text(source)
        self.assert_rejected([VIVE, "check", self.source], "outside Band")

    def test_inferred_choices(self):
        fn = self.export("""pub fn caller(flag raw:word, small:i8) -> wide low bits:word
  left := if flag != 0 then small else -2
  selected := if flag != 0 then f32.from_bits(raw) else -0.0
  return (if flag != 0 then left else i16(256)).bits, left.bits, selected.bits
""", [WORD, WORD, c.c_int8])
        assert observe(fn, 1, 0x7fc00003, -4) == (WORD(-4).value, WORD(-4).value, 0x7fc00003)
        assert observe(fn, 0, 1 << 40, 0) == (256, WORD(-2).value, 0x80000000)
        self.check_framed()

    def test_negative_literals(self):
        fn = self.export("""pub fn caller(flag:word) -> low shifted sign:word
  floor := i64.min
  step := if flag != 0 then -7 else 2
  shift := min(0, -4)
  guard ~0 == (-2 + 1)
  return floor.bits, (step - shift).bits, -1 < 0
""", [WORD])
        assert observe(fn, 0) == (1 << 63, 6, 1)
        assert observe(fn, 1) == (1 << 63, WORD(-3).value, 1)
        self.check_framed()

    def test_negative_literal_domains(self):
        fn = self.export("""fn mask [wrapping] -> value:word
  value = (-1 + -1).bits
pub fn caller(x:i8) -> total high bits:word
  sum:range<-9,-2> := -1 + -1
  digit := if x < 0 then -7 else x
  return i64(sum).bits, digit.high, mask()
""", [c.c_int8])
        assert observe(fn, -1) == (WORD(-2).value, 15, WORD(-2).value)
        assert observe(fn, 48) == (WORD(-2).value, 3, WORD(-2).value)
        self.check_framed()

    def test_wide_extremum(self):
        words = "n, " * 8192
        self.source.write_text(f"pub fn caller(x:u8, n:word):word => max(255 +% 1, x, {words}254)\n")
        for n, expected in [(32, 254), (1024, 1024)]:
            output = subprocess.check_output([VIVE, "run", self.source, "caller", "11", str(n)])
            self.assertEqual(json.loads(output), {"status": "ok", "result": expected})

    def test_wide_mixed_extremum(self):
        body = "min(" * 4096 + "word((true <<% 0) +% x)" + ", 4294967296) +% n" * 4096
        self.source.write_text(f"pub fn caller(x:u32, n:word):word => {body}\n")
        output = subprocess.check_output([VIVE, "run", self.source, "caller", "4294967295", "1"])
        self.assertEqual(json.loads(output), {"status": "ok", "result": 4096})

    def test_deep_right_arithmetic(self):
        body = "x -% min(cap, y -% (" * 1024 + "1" + "))" * 1024
        self.source.write_text(f"pub fn caller(x y cap:word):word\n  n := {body}\n  return n\n")
        for x, y, cap, expected in [(5, 3, 2**64 - 1, 2049), (95, 71, 38, 81)]:
            output = subprocess.check_output([VIVE, "run", self.source, "caller", str(x), str(y), str(cap)])
            self.assertEqual(json.loads(output), {"status": "ok", "result": expected})

    def test_deep_nested_calls(self):
        body = "bump(flip(" * 768 + "x" + "))" * 768
        self.source.write_text("fn bump(x:word):word => x +% 1\n"
                               "fn flip(x:word):word => x ^ 1\n"
                               f"pub fn caller(x:word):word => {body}\n")
        output = subprocess.check_output([VIVE, "run", self.source, "caller", "2"])
        self.assertEqual(json.loads(output), {"status": "ok", "result": 1538})
        self.check_framed()

    def test_generic_extremum_float_precision(self):
        fn = self.export("""fn id<T>(n:T):T => n
pub fn caller(x:f32,n:i8) -> low high:word
  lower:f32 := min(id(1), id(max(min(2, 3), 1)), x)
  upper := max(-id(1), id(-2), x)
  return lower.bits, max((if n < 0 then .(n) else 0), upper).bits
""", [c.c_uint32, c.c_int8], outputs=2)
        assert observe(fn, 0x40000000, 4) == (0x3f800000, 0x40000000)
        assert observe(fn, 0xc0000000, -3) == (0xc0000000, 0xbf800000)
        self.check_framed()

    def test_extremum_order(self):
        fn = self.export("""places: word
arithmetic wrapping
fn max(edit trace:mutview<word>, id x):word
  trace[0] = 10 * trace[0] + id
  if x == 0 fail
  return x
pub fn caller(edit trace:mutview<word>, a b c) -> selected nested order
  chosen := min(`max`(edit trace, 1 a), `max`(edit trace, 2 b), `max`(edit trace, 3 c))
  return chosen, min(min(a b), c), trace[0]
""", [OUT, c.c_size_t, WORD, WORD, WORD])
        trace = (WORD * 1)()
        assert observe(fn, trace, 1, 3, 7, 2) == (2, 2, 123)
        trace[0] = 0
        results = [WORD() for _ in range(3)]
        assert not fn(trace, 1, 3, 0, 2, *(c.byref(v) for v in results))
        assert trace[0] == 12
        self.check_framed()

    def test_unsigned_extrema(self):
        source = """places: word
record Level repr C value:u8 derive copy forget
fn score x:u32 -> key:u32
  if x == u32.max return 0
  return x
fn advance edit x:u16 -> next:u8
  x += 1
  return u8(x)
pub fn caller src:bytes seed -> peak low count
  best := score(u32(seed))
  for raw in src.u32le
    key := score(u32(raw))
    best = max(best key)
  level := Level(0)
  set level(value: u8(max(seed 1)))
  n := u16(level.value & 127)
  let prior:u16
  prior = min(n, advance(edit n))
  return best, prior, n
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 8)(9, 0, 0, 0, 255, 255, 255, 255)
        assert observe(fn, data, 8, 3) == (9, 3, 4)
        assert observe(fn, data, 0, 255) == (255, 127, 128)
        outputs = [WORD(n) for n in (1, 2, 3)]
        assert not fn(data, 0, 256, *(c.byref(x) for x in outputs))
        assert [x.value for x in outputs] == [1, 2, 3]
        self.check_framed()
        path = self.work / "bad.vive"
        path.write_text(source.replace("max(best key)", "max(best seed)"))
        self.assert_rejected([VIVE, "check", path], "does not fit u32")

    def test_scalar_order(self):
        fn = self.export("""places: word
fn tick(edit n) -> old
  old = n
  n +%= 1

fn pair_sum(a b) -> result => a +% b

pub fn caller(edit lane:mutbytes, val n) -> x y end
  lhs := n + tick(edit n)
  rhs := pair_sum(n,tick(edit n))
  if n == tick(edit n)
    lane[n] = tick(edit n)
  i := n -% 3
  lane[i] = move i
  for j in n..tick(edit n) +% 1
    lane[0] = j
  pos := 1
  write lane[edit pos] u8(tick(edit pos))
  lane[3] = pos
  return lhs,rhs,n
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 5)()
        result = observe(fn, data, len(data), 1)
        assert result == (2, 4, 6), result
        assert list(data) == [5, 1, 2, 2, 4], list(data)
        self.check_framed()

    def test_interval_membership(self):
        fn = self.export("""places: word
fn tick(edit n) -> old
  old = n
  n +%= 1
pub fn caller(seed active) -> accepted last n
  value := seed
  guard (&value) in (&value)..=tick(edit value)
  n = value
  accepted = active != 0 && n in 0..=tick(edit n)
  last = tick(edit n) in tick(edit n)..=tick(edit n)
  guard seed in 18446744073709551615..=18446744073709551615 else done
  last = if seed in 9..=2 then 0 else 1
  done:
""", [WORD, WORD])
        for seed in (0, 2**64-2, 2**64-1):
            for active in (0, 1):
                assert observe(fn, seed, active) == (active, seed == 2**64-1, (seed+active+4) % 2**64)
        self.check_framed()

    def test_negated_membership_keeps_edits_and_cleanup(self):
        fn = self.export("""fn tick(edit n:i8):i8
  n +%= 1
  return n
pub fn caller(val n:i8):word
  on fail return 999
  using token := owner.from(121)
  guard !(n in [-128 -2 0 127]) else skip
  guard !((&n) in 0..=tick(edit n))
  return n.bits
  skip:
  return token[0]
""", [c.c_int8])
        seeds = (-128, -3, -2, -1, 0, 1, 127)
        assert [observe(fn, n)[0] for n in seeds] == [121, 2**64 - 2, 121, 0, 121, 999, 121]
        self.check_framed("sourceOwnership", "sourceEvaluation")

    def test_signed_intervals(self):
        fn = self.export("""places: word
pub fn caller(x:i32, lower:i8, upper:i64) -> a b within
  a = (&x) in (&lower)..(&upper)
  b = x in lower..=upper
  within = 0
  guard x in -2..=1 else done
  within = 1
  done:
""", [c.c_int32, c.c_int8, c.c_int64])
        for x in (-2**31, -3, -2, -1, 0, 1, 2, 2**31-1):
            for lo, hi in ((-2, 1), (0, 0), (1, -2), (-128, 2**63-1)):
                assert observe(fn, x, lo, hi) == (lo <= x < hi, lo <= x <= hi, -2 <= x <= 1)
        self.check_framed()
        self.source.write_text("pub fn caller(x:f32)\n  guard x in -1..=x\n")
        self.assert_rejected([VIVE, "check", self.source], "expected an integer")

    def test_word_conditions(self):
        fn = self.export("""places: word
fn tick(edit n) -> old
  old = n
  n +%= 1
pub fn caller(seed) -> low next changed
  n := seed
  saved := n & 7
  while n & 1 != 0
    n +%= 1
  if n ^ (if n & 2 != 0 then tick(edit n) else seed) != 0
    return saved, n, 1
  return saved, n, 0
""", [WORD])
        assert observe(fn, 1) == (1, 3, 0)
        assert observe(fn, 3) == (3, 4, 1)
        self.check_framed()

    def test_signature_types_do_not_narrow_locals(self):
        fn = self.export("""places: word
signature: tag:u8
places item:u16
pub fn caller(n:word) -> value width narrow:word
  let tag, item
  tag = n
  item = 65535
  return tag, tag + 1, word(item +% 1)
""", [WORD])
        assert observe(fn, 65535) == (65535, 65536, 0)
        self.check_framed()

    def test_type_policy(self):
        fn = self.export("""type Count = word
signature: tag:u8
signature edit: saved:word
fn remember(value:word, saved)
  saved = value

places: Count
family Sample operation
  fn operation [checked] n => n - 1

proc physical in val x:word out?:word ok = out err =
  set out 0
  call remember x out -> done done
done:
  sub out out 1
  return ok
end

namespace
  arithmetic wrapping
  instantiate Sample inner
  fn defaults n => n - 1
  pub fn caller [checked] n tag -> inside outside manual
    inside = word(tag)
    if try invoke inner n hit
      inside = hit
    outside = defaults(n)
    manual = physical(n)
""", [WORD, c.c_uint8])
        maximum = (1 << 64) - 1
        assert observe(fn, 0, 13) == (13, maximum, maximum)
        assert observe(fn, 2, 13) == (1, 1, 1)
        self.check_framed()

    def test_computed_match_keys_run_in_order(self):
        fn = self.export("""fn bump(edit k:word):word
  k = k +% 10
  return 1
pub fn caller(x:word):word
  k := x
  match x
    (1 | 4) => k = 7
  n := match k
    3 +% 4 => 8
    2 +% bump(edit k) => 9
    _ => 0
  return k *% 100 +% n
""", [WORD])
        self.check_framed()
        assert [observe(fn, k)[0] for k in (1, 3, 4, 5, 7)] == [1100, 1309, 1400, 708, 708]

    def test_signed_match_captures_selector_before_edit(self):
        source = """fn test(edit v:i8):i8
  v = 2
  return -1
pub fn caller(k:i8):word
  v := k
  n := match v
    i8.min | -127 => 8
    test(edit v) => 9
    1 => 2
    _ => 0
  return if v == 2 then n +% 10 else n
"""
        fn = self.export(source, [c.c_int8])
        assert [observe(fn, k)[0] for k in [-128, -127, -1, 1, 0]] == [8, 8, 19, 12, 10]
        self.check_framed()
        self.source.write_text(source.replace("-127", "18446744073709551615"))
        self.assert_rejected([VIVE, "check", self.source], "outside -128..=127")

    def test_shared_boolean_match_is_exhaustive(self):
        fn = self.export("""fn choose(k:&bool):word
  n := 6
  if k then n += 1
  static for base in [9]
    return match k
      true => n
      false => base
pub fn caller(k:bool):word => choose(&k)
""", [c.c_bool])
        assert [observe(fn, k)[0] for k in (True, False)] == [7, 9]
        self.check_framed()

    def test_boolean_statement_covers_both_exits(self):
        fn = self.export("""fn bump(edit n:word):bool
  n += 2
  return false
pub fn caller(k:bool):word
  bonus := 0
  match k
    true => bonus += 10
  match k
    false => return bonus +% 9
    bump(edit bonus) => return 0
    true => return bonus +% 7
""", [c.c_bool])
        assert [observe(fn, k)[0] for k in (True, False)] == [19, 9]
        self.check_framed()

    def test_match_through_a_named_domain_and_generic(self):
        fn = self.export("""domain Delta = -9..=9
type Change = Delta
fn near<T:integer>(x:&T):word
  return match x
    -1 | 0 => 1
    _ => 2
pub fn caller(k:Change):word
  return match k
    -9 | -3 => 7
    _ => near(&k)
""", [c.c_int64])
        assert [observe(fn, k)[0] for k in [-9, -3, -1, 0, 8]] == [7, 7, 1, 1, 2]
        self.check_framed()

    def test_open_statement_matches(self):
        source = """places: word
codes Tag = Start=1001 Sample=1004 Skip=1008 Tick=1016 End=1032 Last=1064
pub fn caller n other, data:bytes -> ordinal priority payload
  ordinal = 11
  match n as Tag
    Start => ordinal = 1
    Sample => ordinal = 2
    Skip => ordinal = 3
    Tick => ordinal = 4
    End => ordinal = 5
    Last => ordinal = 6
  priority = 31
  match n
    other => priority = 41
    1004 => priority = 42
  payload = 55
  match data
    "" => payload = 17
    "ok" => payload = 18
    "no" => payload = 19
    "present" => payload = 20
"""
        # A complete interval can include the largest unsigned word.
        top = 2**64 - 1
        source += "  match n\n" + "".join(f"    {top-i} => priority = {i}\n" for i in range(6))
        fn = self.export(source, [WORD, WORD, BYTE, c.c_size_t])
        self.check_framed()
        for n, other, text, expected in [
            (top, 0, b"", (11, 0, 17)),
            (top - 5, 0, b"", (11, 5, 17)),
            (top - 6, 0, b"", (11, 31, 17)),
            (0, 0, b"", (11, 41, 17)),
            (1004, 1004, b"no", (2, 41, 19)),
            (1004, 0, b"ok", (2, 42, 18)),
            (1001, 0, b"present", (1, 31, 20)),
            (1064, 0, b"", (6, 31, 17)),
            (1018, 1018, b"zz", (11, 41, 55)),
            (999, 0, b"hole", (11, 31, 55)),
            (1065, 0, b"missing!", (11, 31, 55)),
        ]:
            data = (c.c_uint8 * len(text)).from_buffer_copy(text)
            assert observe(fn, n, other, data, len(text)) == expected

        path = self.work / "bad.vive"
        for body, message in [
            ("match n\n    1 => return 1", "not definitely"),
            ("match data\n    \"hit\" => return 1", "not definitely"),
            ("match n\n    1 | => return 1\n  return 2", "expected a literal after '|'"),
            ("match n\n    x = 1\n    2 => return 2\n  return 3", "expected a match arm"),
        ]:
            path.write_text("places: word\npub fn caller n, data:bytes -> result\n  " + body + "\n")
            self.assert_rejected([NATIVE, "export", path, "caller", "vive_caller"], message)

    def test_match_calls(self):
        source = (HERE / "match_calls.vive").read_text()
        fn = self.export(source, [WORD])
        self.check_framed()
        assert observe(fn, 1) == (2, 12, 11)
        indented = source.replace("1 => tick", "1 =>\n      tick")
        assert observe(self.export(indented, [WORD]), 1) == (2, 12, 11)
        assert not fn(0, c.byref(WORD()), c.byref(WORD()), c.byref(WORD()))

    def test_array_count_can_be_named_array(self):
        fn = self.export("""family Build(`array`=u8(3))
  pub fn caller():word => sizeof<u8[`array`]>()
instantiate Build()
""", [])
        assert observe(fn)[0] == 3
        self.check_framed()

    def test_inline_array_counts_preserve_continuation(self):
        fn = self.export("""pub fn caller():word => sizeof<u8[(2 +
  1)]>()
""", [], outputs=1)
        assert observe(fn) == (3,)
        fn = self.export("""pub fn caller() -> a b c:word => sizeof<array<u8,(2 +
  1)>>(), sizeof<u8[(1 +
  1)]>(), sizeof<array<u8,((u8(1)))>>()
""", [])
        assert observe(fn) == (3, 2, 1)

    def test_array_comparison_keeps_checked_arithmetic(self):
        for body in (" => ", "\n  return "):
            fn = self.export("pub fn caller(array n:word) -> a b c:word" + body
                             + "array < n, 18446744073709551615 + 1 - 1 > n, 0\n", [WORD, WORD])
            assert not fn(2, 4, c.byref(WORD()), c.byref(WORD()), c.byref(WORD()))

    def test_numeric_conversion_names(self):
        source = """fn extend(x:word):word
  a b:u8 := u8(x)
  return word(a) +% word(b)
pub fn caller(word:word) -> ok wide shifted:word
  step := fn(v:word) => v +% 1
  shifted = 100 +% step(word(word))
  if try invoke extend(word, wide)
    return 1, wide, shifted
  return 0, 0, shifted
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 255) == (1, 510, 356)
        assert observe(fn, 256) == (0, 0, 357)
        self.check_framed()
        for text in (source.replace("step", "u8"), "fn i16(x:word):word => x\n" + source,
                     "pub proc word<T> in x:T ok = err =\n  return ok\nend\n",
                     "ambient fn u32 = f32.from_f16_bits\n"):
            self.source.write_text(text)
            self.assert_rejected([VIVE, "check", self.source], "primitive numeric conversion")

    def test_a_new_worker_cannot_redirect_a_constructor(self):
        source = "type Lane = u8\npub fn caller():word\n  return word(Lane(7))\n"
        for text in (source + "fn Lane(n:word):word => 91\n",
                     source.replace("  return", "  Lane := fn(n:word) => 91\n  return")):
            self.source.write_text(text)
            self.assert_rejected([VIVE, "check", self.source], "'Lane' conflicts with a type")

    def test_integer_peer_sets_the_width_of_predicate_arithmetic(self):
        source = """fn price<T>(x:T):word => 99
fn small(x:u8):word => word(x)
bind price<u8> small
pub fn caller(on:bool, n:i16):word
  amount := (255 +% on) +% u8(n)
  return price(amount)
"""
        fn = self.export(source, [c.c_bool, c.c_int16], outputs=1)
        assert observe(fn, True, 1) == (1,)
        assert observe(fn, False, 1) == (0,)
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("255 +% on", "on +% !on").replace("u8(n)", ".(n)"))
        self.assert_rejected([VIVE, "check", self.source], "needs an expected type")

    def test_predicate_xor_uses_its_integer_peer(self):
        source = """fn first<T>(x y:T):T => x
fn fee<T>(x:T):word => 99
fn truth(x:bool):word => 30 +% word(x)
fn wide(x:word):word => 20 +% x
fn narrow(x:u8):word => 10 +% word(x)
bind fee<bool> truth
bind fee<word> wide
bind fee<u8> narrow
pub fn caller(p:bool,n:word) -> plain short parity:word
  return fee(p ^ false), fee(first(p ^ false,u8(n))), fee((p ^ true ^ false) != 0)
"""
        fn = self.export(source, [c.c_bool, WORD])
        assert observe(fn, True, 7) == (21, 11, 30)
        assert observe(fn, False, 7) == (20, 10, 31)
        self.check_framed()
        self.source.write_text(source.replace("fee(p ^ false)", "fee<bool>(p ^ false)"))
        self.assert_rejected([VIVE, "check", self.source], "expects bool", "!= 0")
        self.source.write_text(source.replace("u8(n)", ".(n)"))
        self.assert_rejected([VIVE, "check", self.source], "needs an expected type")

    def test_boolean_arm_leaves_a_checked_integer_conversion_open(self):
        fn = self.export("""record Row<A,B> amount:A tag:B derive copy forget
fn read<A,B>(r:Row<A,B>):A => r.amount
fn price<T>(amount:T):T => amount
fn small(amount:u8):u8 => amount +% 7
bind price<u8> small
pub fn caller(p:bool,n:word) -> toggled limited plain:word
  value:u8 := (if p then true else price(read(Row(.(n),u16(7))))) ^ p
  cap := u8(min((if p then p else price(.(n))),255))
  sum := (if p then true else 255 +% 1) ^ p
  return value, cap, sum
""", [c.c_bool, WORD], outputs=3)
        assert observe(fn, False, 254) == (5, 5, 256)
        assert not fn(False, 300, c.byref(WORD()), c.byref(WORD()), c.byref(WORD()))
        assert observe(fn, True, 300) == (0, 1, 0)
        self.check_framed()

    def test_shifted_conversion_gets_width_from_its_numeric_peer(self):
        source = """record Row<A,B> value:A tag:B derive copy forget
fn first<A,B>(r:Row<A,B>):A => r.value
pub fn caller(live:bool, n:i16) -> shifted toggled:word
  result := if live then (first(Row(.(n),u16(7))) >> u16(0)) +% live else u8(3)
  flip := if live then first(Row(.(n),u16(7))) ^ live else u8(3)
  return result.bits, flip.bits
"""
        fn = self.export(source, [c.c_bool, c.c_int16], outputs=2)
        assert observe(fn, True, 255) == (0, 254)
        assert observe(fn, False, 256) == (3, 3)
        assert not fn(True, 256, c.byref(WORD()), c.byref(WORD()))
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("else u8(3)", "else 3"))
        self.assert_rejected([VIVE, "check", self.source], "a typed peer")

    def test_unary_arithmetic_uses_its_receiving_slot(self):
        fn = self.export("""pub fn caller(x:i16) -> low signed chosen:word
  byte:u8 := ~(.(x) +% 1)
  delta:i16 := -(.(x) + 1)
  mask:u8 := ~(if x == 255 then 255 +% 1 else 1)
  return byte.bits, delta.bits, mask.bits
""", [c.c_int16], outputs=3)
        assert observe(fn, 255) == (255, WORD(-256).value, 255)
        assert observe(fn, 7) == (247, WORD(-8).value, 254)
        assert not fn(256, c.byref(WORD()), c.byref(WORD()), c.byref(WORD()))
        self.check_framed("sourceProgram")

    def test_boolean_choice_requires_conversion_before_complement(self):
        source = """fn pick<T>(edit paid:word,k:u8):T
  fail
fn bit(edit paid:word,k:u8):bool
  paid +%= 1
  return k == 7
bind pick<bool> bit
fn hold<T>(x:&T):&T@x => &x
fn pass<T>(x:T):T => x
record Row<A,B> value:A tag:B derive copy forget
fn front<A,B>(r:&Row<A,B>):&A@r => &r.value
pub fn caller(p:bool,n:word) -> visits value advanced parity selected shifted tagged:word
  paid := 0
  mask := ~u8(if p then pick(edit paid,.(n)) else false)
  next := u8(~(hold(if p then pick(edit paid,.(n)) else false) +% 1))
  last := u8(~(pass(hold(if p then pick(edit paid,.(n)) else false)) ^ false))
  inner := u8(if p then hold(pick(edit paid,.(n))) else false)
  moved := u8(~((if p then pick(edit paid,.(n)) else false) <<% word(9)))
  row := u8(~(front(Row(if p then pick(edit paid,u8(n)) else false,u16(7))) +% 1))
  return paid, mask, next, last, inner, moved, row
"""
        fn = self.export(source, [c.c_bool, WORD], outputs=7)
        assert observe(fn, True, 7) == (6, 254, 253, 254, 1, 253, 253)
        assert observe(fn, False, 300) == (0, 255, 254, 255, 0, 255, 254)
        self.check_framed()
        for prefix in ("~", "~hold"):
            self.source.write_text(source.replace("~u8", prefix))
            self.assert_rejected([VIVE, "check", self.source], "complement requires an integer")

    def test_projected_predicate_keeps_the_shift_width(self):
        fn = self.export("""fn pick<T>(k:u8):T
  fail
fn bit(k:u8):bool => k == 7
bind pick<bool> bit
record Box<T> items:T[1] derive copy forget
pub fn caller(p:bool,n:word):word
  v:u8 := ~(Box([if p then pick(.(n)) else false]).items[0] <<% word(9))
  return word(v)
""", [c.c_bool, WORD], outputs=1)
        assert observe(fn, True, 7) == (253,)
        assert observe(fn, False, 300) == (255,)
        self.check_framed()

    def test_integer_complement(self):
        fn = self.export("""places: word
type Byte = u8
fn next(edit n) -> value:Byte
  value = Byte.from_bits(n)
  n +%= 1
pub fn caller(x) -> low wide signed
  n := x
  low = ~next(edit n)
  wide = n & ~x
  y := ~i8.from_bits(x)
  return low wide y.bits
""", [WORD])
        for x in (0, 127, 128, 255, 2**64 - 1):
            assert observe(fn, x) == (255 - x % 256, WORD((x + 1) & ~x).value,
                                      WORD(~c.c_int8(x).value).value)
        self.check_framed()

    def test_float_endpoints(self):
        fn = self.export("""places: word
type Lane<T> = T
type LaneSample = f32
type Sample = LaneSample
type Index = range<0,7,u16>
type Offset = range<0,7,i16>
type Raw = word
record Tag repr C inf:word nan:word derive copy forget
family Exponent(fetch, F)
  fn fetch(value:F) -> field:word
    return value.bits[F.fraction_bits,F.exponent_bits]
instantiate Exponent(exponent32, Sample)
instantiate Exponent(exponent64, f64)
pub fn caller(x) -> a b c
  guard Index.bit_width == 16, word.bit_width == 64, Sample.bit_width == 32
  guard Lane<Index>.bit_mask == u16.max, Offset.msb_mask == 32768
  guard i8.min.bits == i8(-128).bits, Offset.max.bits == 7
  guard Offset.is_signed != 0, Index.is_signed == 0, Raw.is_signed == 0
  guard Raw.from_bits(x).bits == x
  guard exponent32(Lane<Sample>.inf) == 255, exponent64(1.0) == Lane<Lane<f64>>.exponent_bias
  narrow := -Sample.inf
  wide := f64.nan
  Sample := Tag(x, Sample.nan.bits)
  a = narrow.bits ^ Sample.inf
  b = wide.bits
  select.eq c x 0 f64.inf.bits Sample.nan
""", [WORD])
        assert observe(fn, 0) == (0xff800000, 0x7ff8000000000000, 0x7ff0000000000000)
        assert observe(fn, 1) == (0xff800001, 0x7ff8000000000000, 0x7fc00000)
        self.check_framed()

    def test_bit_constructors(self):
        fn = self.export("""places: word
type Lane<T> = T
type LaneSample = f32
type Sample = LaneSample
type LaneOffset = i64
type Offset = LaneOffset
record View repr C bits:word value:Sample derive copy forget
fn View_from_bits(h:View, n:word) -> raw:word => h.bits ^ n
fn mark(edit data:mutbytes, n) -> raw
  data[0] = 1
  return n
pub fn caller(edit data:mutbytes, n, wide:u64, integer) -> a b c
  sample := Lane<Sample>.from_bits(mark(edit data, n))
  Sample := View(5, sample)
  offset := Offset.from_bits(integer)
  low := i8.from_bits(integer)
  data[1] = u8.from_bits(low.bits).bits
  rows:View[1] := ..0
  rows[0].value = Sample.value
  return rows[0].value.bits, f64.from_bits(wide.bits).bits, Sample.from_bits(offset.bits ^ low.bits)
""", [BYTE, c.c_size_t, WORD, WORD, WORD])
        data = (c.c_uint8 * 2)()
        mask = (1 << 64) - 1
        for n, wide, value in [(0x80000000, 1 << 63, 1 << 63), (0x7fa45678, 0xfff0000000000059, 0x1ff)]:
            narrow = c.c_int8(value).value & mask
            assert observe(fn, data, 2, n, wide, value) == (n, wide, value ^ narrow ^ 5)
            assert list(data) == [1, value & 255]
        data[:] = [0, 7]
        results = [WORD(71), WORD(72), WORD(73)]
        assert not fn(data, 2, 1 << 32, 0, 0, *(c.byref(x) for x in results))
        assert list(data) == [1, 7]
        assert [x.value for x in results] == [71, 72, 73]
        self.check_framed()

    def test_generic_float_product(self):
        fn = self.export("""places: word
fn product<T:float>(x y:T) -> out:T => x * y
fn compute(val xb yb:word) -> out:f32
  let x y:f32
  fp.from_bits(x, xb) ?
  fp.from_bits(y, yb) ?
  return product<f32>(x + y, -y)
pub fn caller(val xb yb) -> narrow wide negzero
  let result:f32, x y z copy:f64
  result = compute(xb, yb)
  narrow = result.bits
  fp.of_word(x, 5)
  fp.of_word(y, 2)
  x, y = y, x
  z = y / x - x
  wide = z.bits
  fp.of_word(z, 0)
  z = product(z, x)
  z = -z
  copy = z
  negzero = copy.bits
""", [WORD, WORD])
        assert observe(fn, 0x3fc00000, 0x40000000) == (
            0xc0e00000, 0x3fe0000000000000, 0x8000000000000000)
        assert observe(fn, 0x4b800000, 0x3f800000)[0] == 0xcb800000
        # Both concrete products retain the authored body alongside compute and caller.
        assert self.check_framed()["framed"] == 4

    def test_signed_rounding(self):
        # The first result is live. Neither signed conversion can refuse.
        fn = self.export("""places: word
pub fn caller x -> echo low high
  echo = x
  low = f32(i32.from_bits(x)).bits
  high = f64(i64.from_bits(x)).bits
""", [WORD])
        x = 2**63 - 1
        assert observe(fn, x) == (x, 0xbf800000, 0x43e0000000000000)
        assert observe(fn, 0) == (0, 0, 0)
        assert observe(fn, 2**63) == (2**63, 0, 0xc3e0000000000000)
        self.check_framed()

    def test_bit_selectors(self):
        source = """places: word
record Row bits:word[2] derive copy forget
proc clear_word(value:word) ok(=) err(=)
  value = 0
fn read_row(xs:word[]):word => xs[1]
fn echo<T>(x:T):T => x
fn combine(a b):word => a ^ b
fn reset(edit raw):word
  raw = 0
  return raw
fn mark(edit trace:mutbytes, digit raw):word
  trace[0] = 10 * trace[0] + digit
  if digit == 1 then guard raw != 0
  return raw
pub fn caller(edit trace:mutbytes, raw pos) -> shifted field fraction
  selected := combine(mark(edit trace, 1, raw), (mark(edit trace, 2, raw)).bits[mark(edit trace, 3, pos),0])
  guard f32.nan.bits[23..=30] == 255
  saved := selected.bits[..=63] & (selected.bits[..word.bit_width] ^ reset(edit selected))
  row:Row := ..0
  row.bits[1] = f64.from_bits(raw).bits[..52]
  let low shift part:word
  invoke read_row(row.bits[..2],low)?
  byte := i8.from_bits(raw)
  offset := u8(60)
  invoke clear_word(saved.bits[..word.bit_width])?
  invoke echo(saved.bits[pos,64],shift)?
  row.bits[0] = raw.bits[pos]
  invoke combine((echo(byte)).bits[offset,8],(echo(row.bits))[0],part)?
  return shift, part, low
"""
        for wrapping in [False, True]:
            mode = "arithmetic wrapping\n" if wrapping else ""
            fn = self.export(mode + source, [BYTE, c.c_size_t, WORD, WORD])
            self.check_framed()
            for pos in [0, 60, 63, 64, 65, 2**64 - 1]:
                for raw in [0, 0x7ff8000000000001, 0xfedcba98876543ff]:
                    trace = (c.c_uint8 * 1)()
                    outputs = [WORD(999) for _ in range(3)]
                    ok = fn(trace, 1, raw, pos, *(c.byref(x) for x in outputs))
                    assert trace[0] == (123 if raw else 1)
                    assert ok == (raw != 0 and (wrapping or pos < 64))
                    shifted = raw >> (pos & 63)
                    high = 15 if raw & 128 else 0
                    expected = [shifted, high ^ (shifted & 1), raw & (2**52 - 1)]
                    assert [x.value for x in outputs] == (expected if ok else [999] * 3)
        path = self.source
        for count, message in [("pos", "constant bit count"), ("65", "exceeds word width")]:
            path.write_text(source.replace("saved.bits[pos,64]", f"saved.bits[pos,{count}]"))
            self.assert_rejected([VIVE, "check", path], message)

    def test_shared_scalar_bits(self):
        fn = self.export("""domain Code = i8
type Loan = &Code
fn read_byte(raw:&word):Code => Code.from_bits(raw)
fn signs<Code:float>(x:&Code, code:Loan):word => x.msb + code.msb
fn lend<T:integer>(x:&T, edit visits:word) -> item:&T@x
  visits++
  return &x
pub fn caller(raw:word) -> visits negatives tail:word
  n := 0
  x := read_byte(&raw)
  bits := lend(&x, edit n).bits[59 + n,8]
  y := f64.from_bits(raw)
  return n, signs(&y, &x), bits
""", [WORD])
        for raw in [0, 128, 1 << 63, 0xfff00000000000ff]:
            negative = (raw >> 7) & 1
            assert observe(fn, raw) == (1, (raw >> 63) + negative, 15 * negative)
        self.check_framed()

    def test_scalar_parts(self):
        source = """places: word
type Small = i8
record Row repr C low high msb derive copy forget
fn echo<T>(x:T) -> out:T => x
fn next(edit count, raw) -> item:Small
  count += 1
  return Small.from_bits(raw)
pub fn caller(raw:word) -> small single wide
  calls := 0
  sign := (next(edit calls, raw)).msb
  guard calls == 1
  x := Small.from_bits(raw)
  cells:Small[1] := ..0
  cells[0] = x
  guard cells[0].msb == sign && cells[0].high == (echo(x)).high
  row:Row := Row(cells[0].low, cells[0].high, sign)
  packed := (row.msb << 8) | (row.high << 4) | row.low
  f := f32.from_bits(raw.low)
  scalar := (f.msb << 32) | (f.high << 16) | f.low
  d := f64.from_bits(raw)
  guard d.msb == raw.msb
  guard (raw ^ 1).low == (raw.low ^ 1)
  guard f32.nan.msb == 0 && f32.nan.high == 0x7fc0 && f32.nan.bits.high == 0
  guard f64.inf.high == 0x7ff00000 && (-f32.inf).msb != 0
  return packed, scalar, (d.high << 32) | d.low
"""
        fn = self.export(source, [WORD])
        for raw in [0, 129, 255, 0x80000000, 0x8000000000000000, 0x7ff12345ffc123fe,
                    0xfff800007f850001]:
            small = (raw & 255) | ((raw & 128) << 1)
            single = (raw & 0xffffffff) | ((raw & 0x80000000) << 1)
            assert observe(fn, raw) == (small, single, raw)
        self.check_framed()


if __name__ == "__main__":
    unittest.main()
