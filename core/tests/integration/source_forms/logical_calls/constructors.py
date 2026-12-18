"""Product construction, field updates and cleanup on refusal."""
import ctypes as c
import unittest

from caller import BYTE, Caller, VIVE, WORD, observe


class Constructors(Caller):
    def test_nested_position_origins_follow_field_names(self):
        source = """opaque record Position anchored bytes offset:word
opaque record Side anchored bytes pos:Position data:bytes
opaque record Pair paired left right right left:Side

fn start a b:bytes, i:word -> pos:Pair@a&b
  return Pair(Side(Position(0), b[..]), .(.(i), a[..]))

pub fn caller i:word -> index x y:word
  a := "PQ"
  b := "rs"
  pos := start(a, b, i)
  unpack pos right left
  unpack right r rd
  unpack left l ld
  using r
  using l
  return l.offset, ld[l.offset], rd[r.offset]
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 1) == (1, ord("Q"), ord("r"))

        # The first field is right. Its borrowed bytes must come from b.
        bad = self.work / "wrong.vive"
        bad.write_text(source.replace("b[..]", "a[..]"))
        self.assert_rejected([VIVE, "check", bad], "record payload must derive from 'b'")

    def test_case_payload_inherits_its_view(self):
        source = """opaque record Cursor anchored bytes offset:word
sealed variant Step anchored bytes = Ready pos:Cursor | End

fn begin view:bytes, i:word -> step:Step@view
  if i >= view.len return End()
  return Ready(Cursor(i))

pub fn caller i:word -> at size value:word
  view := "pq"
  using step := begin(view, i)
  with edit step as Ready(held)?
    return held.offset, view.len, view[held.offset]
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 1) == (1, 2, ord("q"))
        self.check_framed()
        fields = [WORD(999) for _ in range(3)]
        assert not fn(2, *(c.byref(field) for field in fields))
        assert all(field.value == 999 for field in fields)

    def test_constructor_ranges(self):
        source = """record Sample<T>
  tag:word
  low high:T
  scale:u8
  derive copy forget

pub fn caller(low high:word) -> a b c:word
  row:Sample<word> := Sample(17, .., 2)
  base:Sample<word> := Sample(..3)
  return row.low, row.high, row.tag + word(row.scale) * word(base.scale) + base.high
"""
        fn = self.export(source, [WORD, WORD])
        assert observe(fn, 41, 73) == (41, 73, 26)
        # The repeated literal must fit the last field even when it fits the others.
        bad = self.work / "bad.vive"
        bad.write_text(source.replace("..3", "..256"))
        self.assert_rejected([VIVE, "check", bad], "outside u8")

        # A C layout alone does not grant permission to copy a nested field.
        bad.write_text("record Key repr C id:word\nrecord Pair first last:Key derive copy forget\n")
        self.assert_rejected([VIVE, "check", bad], "cannot derive")

    def test_imported_field_defaults(self):
        (self.work / "bounds.vive").write_text("""places: u16
signature: start first:u8
pub record Bounds repr C start stop derive copy forget
pub record Sample repr C
  tag:u8 first last
  count:u32
  derive copy forget
""")
        fn = self.export("""import "bounds.vive" (Bounds, Sample)
places: word
pub fn caller(value) -> a b c
  pair := Bounds(u16(value), 7)
  row := Sample(9, pair.start, pair.stop, count: 65536)
  return word(row.first) + word(row.count), sizeof<Bounds>(), sizeof<Sample>()
""", [WORD])
        assert observe(fn, 511) == (66047, 4, 12)
        self.check_framed()

    def test_private_field_conversion_uses_the_callers_arithmetic(self):
        (self.work / "tiny.vive").write_text("""type Small = u8
pub record Tiny value:Small derive copy forget
""")
        for mode, overflow in [("checked", 1000), ("wrapping", 0)]:
            fn = self.export(f"""import tiny (Tiny)
type Small = u16
pub fn caller [{mode}] (n:word):word
  on fail return 1000
  row := Tiny(.(n + 1))
  return word(row.value)
""", [WORD])
            assert [observe(fn, n)[0] for n in (254, 255, 2**64 - 1)] == [255, 1000, overflow]
            self.check_framed("sourceProgram")

        for result in ("Tiny => Tiny(n)?", "u8 => n??"):
            self.source.write_text(f"import tiny (Tiny)\npub fn caller(n:u8):{result}\n")
            self.assert_rejected([VIVE, "check", self.source], "S_SYNTAX", "?")

    def test_numeric_constructors_need_a_destination_or_peer(self):
        caller = """record Pair<T> a:T b:T derive copy forget
fn id<T>(v:T):T => v
pub fn caller():word
  x := 0.25
  y := 0.5
"""
        fn = self.export(caller + """  row := Pair(.(x), 0.0)
  rows := [Pair(id(.(x)), 16777217.0), .(0, f32(0))]
  n := id<word>(if x < y then .(x) else 5)
  return if .(x) < y && row.a.bits == x.bits && rows[0].b == 16777216.0 && n == 0 then 1 else 0
""", [], outputs=1)
        assert observe(fn) == (1,)
        for body in ("return if .(x) < .(y) then 1 else 0",
                     "a := [.(x), .(y)]\n  return word(a[0])",
                     "return (.(x) +% 1).bits",
                     "return (if x < y then .(x) else 1).bits",
                     "return word(Pair(.(x), 0).a)",
                     "return word(Pair(id(.(x)), 0).a)",
                     "v := id(if x < y then .(x) else .(y))\n  return word(v)",
                     "v := id(if x < y then .(x) + 0 else 0)\n  return word(v)",
                     "rows := [Pair(.(x), 0), Pair(.(x), 0)]\n  return word(rows[0].a)",
                     "rows := [.(.(x), 0), Pair(-1, 0)]\n  return word(rows[0].a)"):
            self.source.write_text(caller + "  " + body + "\n")
            self.assert_rejected([VIVE, "check", self.source], "needs an expected",
                                 f"caller.vive:{len(caller.splitlines()) + 1}:")

    def test_anonymous_conversion_needs_the_matching_field(self):
        bill = ".(.(debit(edit n,x)),255 +% 1)"
        peer = "Charge(word(7),u8(9))"
        for choice, skipped in [(f"if p then {bill} else {peer}", 17),
                                (f"[{peer},{bill}][if p then 1 else 0]", 106)]:
            source = f"""record Fee<A,B> amount:A extra:B derive copy forget
type Charge<X,Y> = Fee<Y,X>
fn debit(edit n:word,x:i64):i64
  n +%= 5
  return x
pub fn caller(x:i64,p:bool):word
  n := 1
  on fail return 100 +% n
  row := {choice}
  return n +% row.amount +% row.extra.bits
"""
            fn = self.export(source, [c.c_int64, c.c_bool], outputs=1)
            assert observe(fn, 3, True) == (9,)
            assert observe(fn, -1, True) == (106,)
            assert observe(fn, -1, False) == (skipped,)
            self.check_framed("sourceProgram")
            self.source.write_text(source.replace("word(7)", "7"))
            self.assert_rejected([VIVE, "check", self.source], "needs an expected")

    def test_issued_amount_uses_the_peer_width_before_addition(self):
        fn = self.export("""record Fee<A,B> amount:A tag:B derive copy forget
fn issue<A,B>(x:A,k:B):Fee<A,B> => Fee<A,B>(x,k)
pub fn caller(x:u8) -> peer wider chosen:word
  rows := [issue(.(x) +% 1,u8(0)),.(u8(1),u8(9))]
  wide := [issue(.(x) +% 1,u8(0)),.(word(1),u8(9))]
  named := [issue(word(x) +% 1,u8(0)),.(u8(1),u8(9))]
  return rows[0].amount.bits, wide[0].amount.bits, named[0].amount.bits
""", [c.c_uint8])
        assert observe(fn, 255) == (0, 256, 256)
        self.check_framed("sourceProgram")

    def test_defaults_after_input_groups(self):
        fn = self.export("""places: word
arithmetic wrapping
signature X x
signature Y y
record Triple x y:word fee:word=3 derive copy forget
fn score(..one:X, ..two:Y, fee=5, scale=1) => one.x + two.y + fee * scale
pub fn caller ..left:X ..right:Y fee -> a b c
  if fee != 0
    row := Triple(..left, ..right)
    return row.fee, score(..left, ..right), score(..left, ..right, y: 11)
  picked := Triple(..left, ..right, fee: 7)
  first := score(..left, ..right, 6, scale: 2)
  last := score(..left, ..right, two.y: 11, scale: picked.fee)
  return picked.fee, first, last
""", [WORD, WORD, WORD])
        assert observe(fn, 4, 5, 100) == (3, 14, 20)
        assert observe(fn, 4, 5, 0) == (7, 21, 50)
        self.check_framed()

    def test_field_initializers(self):
        (self.work / "width.vive").write_text("pub opaque record Width open in caller.vive x y:u8=7 derive copy forget\n")
        fn = self.export("""import "width.vive" (Width)
places: word
arithmetic wrapping
type Narrow = i8
record Packet<T>
  delta:Narrow = -0x2_f
  count:T
  x y = 0x10
  derive copy forget
type Item = Packet<word>
pub fn caller count -> a b c
  w:Width := .()
  x := count
  p := Item(count: count)
  q := Item(2, count)
  r := Item(..q x: 8)
  f := Item(..)
  z := Item(..0)
  return (p.delta.bits & 255) + p.count + word(w.x), p.x + q.y + r.x + r.delta.bits, f.x + f.y + z.y
""", [WORD])
        assert observe(fn, 3) == (219, 42, 32)
        self.check_framed()

        bad = self.work / "bad.vive"
        for field, body, reason in [
            ("word", "row := Pair(x: x)", "missing required record field 'fee'"),
            ("word=3", "row := Pair(1)", "missing required record field 'x'"),
            ("word=3", "row := Pair(fee: 1)", "missing required record field 'x'"),
            ("word", "p := Box(x)\n  row := Pair(..p)", "has no field 'fee'"),
            ("u8=256", "row := Pair(1, 2)", "integer field in range"),
            ("f32=0", "row := Pair(1, 2)", "integer field in range"),
        ]:
            bad.write_text(f"places: word\nrecord Box x derive copy forget\nrecord Pair fee:{field} x derive copy forget\npub fn caller(x):word\n  {body}\n  return row.x\n")
            self.assert_rejected([VIVE, "check", bad], reason)

    def test_contextual_constructor(self):
        source = """record Pair high low:word derive copy forget
record Box<T> pair:T tag:u8 derive copy forget
fn make(high low:word) -> box:Box<Pair> => .(.(..), 7)
fn score(box:Box<Pair>) -> value:word => 10 * box.pair.high + box.pair.low
pub fn caller(high low:word) -> a b c:word
  box := make(..)
  box.pair = .(low, high)
  return score(.(.(..), 3)), box.pair.high, word(box.tag)
"""
        fn = self.export(source, [WORD, WORD])
        assert observe(fn, 9, 4) == (94, 4, 7)
        self.check_framed()

        bad = self.work / "bad.vive"
        bad.write_text(source.replace("box := make(..)", "box := .(.(..), 7)"))
        self.assert_rejected([VIVE, "check", bad], "needs an expected type")

    def test_variant_choice_infers_parameters_across_cases(self):
        for cost, later in [("7", 7), ("if n == 0 then 7 else Rate::At.cost", 249)]:
            source = f"""codes Rate columns cost:u8
  At 249
variant Fare<I,J> = Full item:I fee:J | Just item:I derive copy forget
pub fn caller(n:word):word
  fare := if n != 1 then Fare.Full(255 +% 1,{cost}) else Fare.Just(u8(5))
  match fare
    Full(item,fee) => return word(item) +% fee
    Just(item) => return word(item)
"""
            fn = self.export(source, [WORD], outputs=1)
            assert observe(fn, 0) == (7,)
            assert observe(fn, 1) == (5,)
            assert observe(fn, 2) == (later,)
            self.check_framed()

        # The fee fixes J. Neither anonymous conversion can determine I.
        self.source.write_text("""variant Fare<I,J> = Full item:I fee:J | Just item:I derive copy forget
fn issue<I,J>(v:I,f:J):Fare<I,J> => Fare.Full<I,J>(v,f)
pub fn caller(x:f64):word
  fares := [issue(.(x),u8(7)),Fare.Just(.(x))]
  return fares.len
""")
        self.assert_rejected([VIVE, "check", self.source], "needs an expected")

    def test_nested_cases_take_the_family_from_a_peer(self):
        source = """record Box<T> item:T derive copy forget
variant Fare<I> = Paid n:I derive copy forget
fn keep<T>(v:T):T => v
pub fn caller(n:word):word
  row := if n > 0 then Box(if n == 1 then keep(.Paid(u8(7))) else .Paid(u8(5))) else Box(Fare.Paid(u8(3)))
  match row.item
    Paid(fee) => return fee.bits
"""
        fn = self.export(source, [WORD], outputs=1)
        assert [observe(fn, n)[0] for n in range(3)] == [3, 7, 5]
        self.check_framed()

    def test_qualified_variant(self):
        source = """variant Count = Some n:word | Empty derive copy forget
type Tiny = Maybe<u8>

pub fn caller(n:word) -> value a b:word
  big := Maybe.Some(n)
  other := Count.Some(n)
  vacant := Maybe.Empty<u8>()
  on fail return big.tag, other.tag, vacant.tag
  tiny:Tiny := Maybe.Some(u8(n))
  match tiny
    Empty => fail
    Some(x) => return word(x), big.tag, other.tag

variant Maybe<T> = Empty | Some value:T derive copy forget
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 255) == (255, 1, 0)
        assert observe(fn, 256) == (1, 0, 0)
        self.check_framed()

        bad = self.work / "bad.vive"
        for case, reason in [("Empty()", "cannot infer 'T' for 'Maybe'"),
                             ("Missing()", "unknown Maybe alternative 'Missing'"),
                             ("Some()", "'Maybe.Some' expects 1 field, found 0. Missing 'value'")]:
            bad.write_text(source.replace("Maybe.Empty<u8>()", "Maybe." + case))
            self.assert_rejected([VIVE, "check", bad], reason)

        # The aliased variant holds a loan across a call on the same receiver.
        source = """variant Maybe<T> = Empty | Some value:T derive copy forget
record Receiver base:word derive copy forget
sealed variant Held anchored Receiver = Present field:ref<word>
type View = Held
fn hold(p:&Receiver) -> item:View@p
  if p.base != 0 return View.Present(&p.base)
  return Held.Present(&p.base)
fn Receiver_Empty(self:&Receiver) -> n:word
  return self.base
pub fn caller(n:word) -> x y z:word
  receiver := Receiver(n)
  item := hold(&receiver)
  match item
    Present(..) =>
      ref.word(y, field)
      return receiver.Empty() +% 3, y, 0
"""
        bad.write_text(source.replace("receiver", "Maybe"))
        self.assert_rejected([VIVE, "check", bad], "ambiguous 'Maybe.Empty'", "rename the receiver")
        fn = self.export(source, [WORD])
        assert observe(fn, 4) == (7, 4, 0)
        assert observe(fn, 0) == (3, 0, 0)
        self.check_framed()

    def test_private_places_keep_case_and_worker_spellings(self):
        fn = self.export("""variant Report = Value payload:word derive copy forget
fn Value(x:word):Report => Report.Value(x +% 1)
fn clz<T>(x:T):word => 42
fn read(take r:Report):word
  match r
    Value(v) => return v
fragment Pick(place a, place b, place c, n, syntax worker)
  Value := n
  `clz` := Value
  a = Report.Value(`clz`)
  b = worker(Value)
  `sizeof` := 9
  c = clz<word>(Value) +% sizeof<word>() +% `sizeof`
pub fn caller(n:word) -> bare called explicit:word
  let x:Report
  let y:Report
  expand Pick(x, y, explicit, n, `Value`)
  return read(move x), read(move y), explicit
""", [WORD])
        assert observe(fn, 17) == (17, 18, 59)
        self.check_framed()

    def test_quoted_call_in_a_variant_context(self):
        fn = self.export("""variant Report = Value payload:word derive copy forget
fn Value(n:word):Report
  guard n != 0
  return Report.Value(n +% 1)
fn read(take item:Report):word
  match item
    Value(v) => return v
pub fn caller(n:word) -> bare chosen argument:word
  x:Report := .Value(n)
  y:Report := if n == 0 then Report.Value(17) else `Value`(n)
  return read(move x), read(move y), read(`Value`(n +% 1))
""", [WORD])
        assert observe(fn, 0) == (0, 17, 2)
        assert observe(fn, 5) == (5, 6, 7)
        self.check_framed()

        self.source.write_text(self.source.read_text().replace('x:Report := .Value', 'x:Report := Value'))
        self.assert_rejected([VIVE, "check", self.source],
                             "'.Value(...)' for the case or '`Value`(...)' for the procedure")

    def test_imported_case_errors(self):
        (self.work / "model.vive").write_text("module model\npub variant Item<T> = Empty | Value v:T\n")
        for binding, reason in [
            ("item := .Value(1)", ".Value(...) needs an expected variant"),
            ("item:db.Item<word> := .Missing()", "with a 'Missing' case"),
            ("item := db.Item.Missing()", "unknown db.Item alternative 'Missing'"),
            ("item := db.Item.Empty()", "cannot infer 'T' for 'db.Item'"),
            ("item := db.Item.Value(1, 2)", "'db.Item.Value' expects 1 field"),
            ("item:db.Item<word> := Value(1, 2)", "'Value' expects 1 field"),
        ]:
            self.source.write_text(f"import model as db\npub fn caller():word\n  {binding}\n  return item.tag\n")
            self.assert_rejected([VIVE, "check", self.source], reason)

    def test_inferred_record(self):
        source = """record Pair<T> left right:T derive copy forget
type Row<U> = Pair<U>
record Wrap<T> pair:Pair<T> derive copy forget
fn next(edit seen:word, digit stop:word) -> value:u16
  seen = seen * 10 + digit
  guard digit != stop
  return u16(digit)
pub fn caller(stop:word) -> seen a b:word
  seen = 0
  miss:Row<u16> := Pair(55 66)
  on fail return seen, miss.left, miss.right
  row := Row(next(edit seen, 1, stop), next(edit seen, 2, stop))
  wrap := Wrap(pair: row)
  chosen := Pair(7, ..wrap.pair)
  return seen, word(chosen.left), word(chosen.right)
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 0) == (12, 7, 2)
        assert observe(fn, 1) == (1, 55, 66)
        assert observe(fn, 2) == (12, 55, 66)
        self.check_framed()

        bad = self.work / "bad.vive"
        for old, new, reason in [
            ("Pair(7,", "Pair(i16(stop),", "Convert the operands to one integer type"),
            ("Wrap<T>", "Wrap<T,K>", "cannot infer 'K'"),
        ]:
            bad.write_text(source.replace(old, new))
            self.assert_rejected([VIVE, "check", bad], reason)

    def test_computed_field_context(self):
        source = """record Pair<T> left right:T derive copy forget
fn next(edit seen:word, n:word) -> item:u16
  seen++
  return u16(n)
pub fn caller(n:word) -> seen total fraction:word
  seen = 0
  on fail return seen 11 12
  p := Pair(7, next(edit seen, n))
  row := [next(edit seen, n + 1), 1]
  ratio := Pair(f32(2), 1.5)
  return seen, word(p.left +% p.right) + word(row[0] +% row[1]), ratio.right.bits
"""
        fn = self.export(source, [WORD])
        # Both additions wrap in u16. The first refusal skips the second edit.
        assert observe(fn, 65534) == (2, 5, 0x3fc00000)
        assert observe(fn, 65535) == (2, 11, 12)
        assert observe(fn, 65536) == (1, 11, 12)
        self.check_framed()

        bad = self.work / "bad.vive"
        bad.write_text(source.replace("Pair(7,", "Pair(i8(7),"))
        self.assert_rejected([VIVE, "check", bad], "matches both 'i8' and 'u16'")

    def test_checked_integer_payload_takes_only_an_open_width(self):
        fn = self.export("""record Box<T> value:T derive copy forget
fn id<T>(x:T):T => x
pub fn caller(n:u16) -> wrapped signed typed:word
  on fail return 11 12 13
  byte := Box<u8>(u8(id(255) +% 1))
  last := i8(id(-128) -% 1)
  input := Box<u8>(u8(id(n) +% 1))
  return byte.value, last.bits, input.value
""", [c.c_uint16])
        assert observe(fn, 254) == (0, 127, 255)
        assert observe(fn, 255) == (11, 12, 13)
        assert observe(fn, 65535) == (0, 127, 0)
        self.check_framed("sourceProgram")

    def test_temporary_fields_and_elements_keep_type_arguments(self):
        fn = self.export("""record Mark<T> code:u8 derive copy forget
type Byte = Mark<u8>
record Box<T> item:T derive copy forget
record Pair<A,B> low:A high:B derive copy forget
fn box<T>(edit count:word, x:T):Box<T>
  count += 1
  return Box(x)
fn index(edit count:word):word
  count += 1
  return 0
fn pack<T>(x:T):T[1] => [x]
fn first<A,B>(pair:Pair<A,B>):A => pair.low
fn pick<T>(tag:Mark<T>, y:T):T => y
fn sum<F:float>(a b:F):F => a + b
pub fn caller(n:u8) -> projected nested count:word
  tag:Mark<f32> := .(n)
  byte:Byte := .(n)
  calls := 0
  a := pick(box(edit calls, tag).item, 16777216.0)
  b := sum(1.0, pick(first(Pair(low:tag, high:1)), 16777216.0))
  c := pick(pack(byte)[index(edit calls)], 255) +% 1
  return a.bits, b.bits, calls +% word(c)
""", [c.c_uint8])
        assert observe(fn, 255) == (0x4B800000, 0x4B800000, 2)
        self.check_framed("sourceProgram")

    def test_match_reads_the_completed_owner_type(self):
        fn = self.export("""record Cell<T> amount:T derive copy forget
fn read<T>(v:Cell<T>):T => v.amount
fn price<I:integer>(edit seen:word,n:I):I
  seen += I.bit_width
  return n
pub fn caller(p:bool) -> paid row elem opened:word
  seen := 0
  x:word := match p
    true => Cell(price(edit seen,255 +% 1)).amount
    _ => u8(7)
  y := match p
    false => u8(7)
    _ => [price(edit seen,255 +% 1)][0]
  z:word := match p
    true => read(Cell(price(edit seen,255 +% 1)))
    _ => u8(7)
  return seen,x,y,z
""", [c.c_bool], outputs=4)
        self.assertEqual(observe(fn, True), (136, 256, 256, 0))
        self.assertEqual(observe(fn, False), (0, 7, 7, 7))
        self.check_framed("sourceProgram")

    def test_a_literal_defaults_only_its_parameter(self):
        source = """record Tag<I> marker:word derive copy forget
fn one<I:integer>(tag:Tag<I>):I => 1
type Same<T> = T
fn emit<U,I:integer>(flag:U):Same<I> => 1
pub fn caller() -> narrow wide added:word
  a := [one(Tag(7)), u8(255)]
  b := [emit(7), 255]
  c := [emit(false) +% 0, u8(255)]
  return (a[0] +% a[1]).bits, (b[0] +% b[1]).bits, (c[0] +% c[1]).bits
"""
        fn = self.export(source, [])
        assert observe(fn) == (0, 256, 0)
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("0, u8(255)", "0, .(255)"))
        self.assert_rejected([VIVE, "check", self.source], "needs an expected")
        for v in ("one(Tag(7))", "emit(7)"):
            self.source.write_text(source.replace("one(Tag(7)), u8(255)", f"{v}, {v}"))
            self.assert_rejected([VIVE, "check", self.source], "cannot infer")

    def test_sibling_width_does_not_change_the_nominal_argument(self):
        source = """record Tag<I> amount:word derive copy forget
record Both<A,B> front:A back:B derive copy forget
fn price<I:integer,U>(r:Both<Tag<I>,U>, k:I):word => word(k +% 1) +% r.front.amount
pub fn caller(n:word, on:bool) -> same promoted retyped:word
  x:Tag<u8> := .(n)
  y:Tag<u16> := .(3)
  a := price((if on then .(Tag<u16>(x.amount), u16(0)) else Both(y, u16(0))), 255)
  b := price((if on then .(Tag<u16>(x.amount), u8(0)) else Both(y, u16(0))), 255)
  c := price((if on then .(x, u8(0)) else Both(Tag<u8>(y.amount), u16(0))), 255)
  return a, b, c
"""
        fn = self.export(source, [WORD, c.c_bool])
        assert observe(fn, 5, True) == (261, 261, 5)
        assert observe(fn, 5, False) == (259, 259, 3)
        self.check_framed("sourceProgram", "sourceEvaluation")

        self.source.write_text(source.replace("Tag<u16>(x.amount)", "x"))
        self.assert_rejected([VIVE, "check", self.source], "Tag<u8>", "Tag<u16>")

    def test_boolean_peers_use_the_integer_width(self):
        source = """type Label = u8
record Pair<T> a b:T derive copy forget
fn id<T>(x:T):T => x
fn left<T>(a b:T):T => a
fn sum<T:integer>(a b:T):T => a +% b
fn flip(edit v:bool):Label
  v = !v
  return 7
fn width<I:integer>(tag:I):word => I.bit_width
pub fn caller(on:bool) -> before width after:word
  b:bool := on
  n:Label := 7
  t := left(id(b), id(n))
  xs := [b,n]
  row := Pair(b, flip(edit b))
  k := sum(true, u8(255))
  return word(t) +% word(xs[0]) +% word(row.a), width(row.a), word(b) +% word(k)
"""
        fn = self.export(source, [c.c_bool])
        assert observe(fn, False) == (0, 8, 1)
        assert observe(fn, True) == (3, 8, 0)
        self.check_framed("sourceProgram")

        bad = self.work / "positive.vive"
        bad.write_text(source.replace("= u8", "= range<1,7,u8>"))
        self.assert_rejected([VIVE, "check", bad], "bool", "Label")
        bad.write_text(source.replace("left(id(b), id(n))", "left<bool>(id(b), -1)"))
        self.assert_rejected([VIVE, "check", bad], "bool", "integer literal -1")

        self.source.write_text("""record Pair<A,B> first:A last:B derive copy forget
pub fn caller(x:u8,p:bool):word
  row := if p then Pair(255 +% 1,1) else Pair(x,p)
  return row.first.bits
""")
        self.assert_rejected([VIVE, "check", self.source], "bool")

    def test_selected_float_loan_uses_its_own_nominal_argument(self):
        fn = self.export("""record FloatKey<P> value:f32 derive copy forget
type Key<P> = FloatKey<P>
fn read<P>(v:&Key<P>):&f32@v
  guard sizeof<P>() == 4
  return &v.value
pub fn caller(n:word):word
  a:Key<f32> := .(f32(n))
  b:Key<f64> := .(1.0)
  x:f32 := if n != 0 then read(a) else read(b)
  return x.bits
""", [WORD], outputs=1)
        assert observe(fn, 77) == (0x429A0000,)
        assert not fn(0, c.byref(WORD()))
        self.check_framed("sourceProgram")

    def test_borrowed_inputs_use_their_numeric_width(self):
        fn = self.export("""type Byte = u8
type Count = u16
fn id<T>(x:T):T => x
fn read<K>(k:K, v:&Byte):&Byte@v => &v
fn bit(v:&word):&word@v => &v
fn save<K>(k:K, v:Count):Count => v
fn hold<K>(k:K, v:&K):&K@v => &v
pub fn caller(p:bool, n:word) -> count bits flag:word
  r := if p then read(n, 255) else read(n, id(255) +% 1)
  v:u8 := r
  w := save(n, v)
  key:f32 := 0.0
  a := if p then hold(key, id(16777216.0) + 1.0) else hold(key, 16777217.0)
  x:f32 := a
  z:bool := !p
  b := bit(if n == 0 then p else id(z))
  z = p
  return word(w), x.bits, b
""", [c.c_bool, c.c_uint64])
        assert observe(fn, True, 0) == (255, 0x4B800000, 1)
        assert observe(fn, False, 0) == (0, 0x4B800000, 0)
        assert observe(fn, False, 1) == (0, 0x4B800000, 1)
        self.check_framed("sourceProgram")

    def test_computed_records_take_widths_from_separate_inputs(self):
        fn = self.export("""record Row<A,B> value:A tag:B derive copy forget
record Box<T> v:T derive copy forget
fn inside<T>(b:Box<T>):T => b.v
fn keep<T>(a b:T):T => a
fn size<A,B>(r:Row<A,B>, n:B):word => sizeof<B>()
fn read<B,A>(n:B, r:Row<A,B>):B => r.tag
fn item<T>(n:&T, b:Box<T>):T => b.v
pub fn caller() -> storage wrapped width:word
  whole := keep<Row<u8,word>>(inside(Box(Row(u8(3),0))), .(0,u16(5)))
  fresh := keep(Row(255,u16(2)), .(u8(5),0))
  fixed := size([.(0,u8(1)), fresh][0], 255)
  next := read(fixed, Row(u16(2),fresh.value +% 1))
  last := item(fresh.value, Box(255 +% 1))
  return size(whole,255), next +% word(last), fixed
""", [])
        assert observe(fn) == (8, 0, 2)
        self.check_framed("sourceProgram", "selectedExecution")

    def test_a_local_byte_format_survives_a_generic_alias(self):
        source = """packed P value:u16le
type Same<F> = F
type Packet = Same<bytes<P>>
fn first(data:Packet):word => data.value[0]
pub fn caller():word
  data:bytes := "ab"
  return first(data.P)
"""
        fn = self.export(source, [], outputs=1)
        assert observe(fn) == (0x6261,)
        self.check_framed("sourceProgram")
        for view in ("bytes", "mutbytes"):
            self.source.write_text(source.replace("bytes<P>", f"{view}<Missing>"))
            self.assert_rejected([VIVE, "check", self.source], "byte layout", "Missing")

    def test_specialization_preserves_format_and_prefix_names(self):
        fn = self.export("""fn last<prefix:integer>(x:prefix) -> value:prefix
  let cur:array<array<prefix,2>,prefix>
  xs:prefix[2] := [x, 255]
  array.open cur xs
  using cur
  prefix.take cur value ?
fn lend<u16le>(x:u16le,data:bytes<u16le>) -> part:bytes<u16le>@data => data[..]
pub fn caller(n:u8) -> first second wrapped:word
  data:bytes := "ab"
  a := lend(n,data.u16le)
  b := lend<u8>(n,data.u16le)
  return a[0], b[0], word(last(n) +% 1)
""", [c.c_uint8])
        assert observe(fn, 3) == (0x6261, 0x6261, 0)
        self.check_framed("sourceProgram", "selectedExecution")

    def test_folded_size_checks_the_arguments_of_an_opaque_type(self):
        (self.work / "keys.vive").write_text("pub opaque record Key<T> item:T derive copy forget\n")
        source = """import keys (Key)
type Same<K> = K
pub fn caller():word => sizeof<Same<Key<u8>>>()
"""
        fn = self.export(source, [], outputs=1)
        assert observe(fn) == (1,)
        for invalid in ("Key", "Missing"):
            self.source.write_text(source.replace("Key<u8>", invalid))
            self.assert_rejected([VIVE, "check", self.source], invalid)

    def test_choice_defaults_the_remaining_field(self):
        fn = self.export("""record Pair<A,B> front:A back:B derive copy forget
pub fn caller(x:u8, on:bool) -> left right back:word
  a := if on then Pair(255 +% 1, 3) else Pair(x, 4)
  b := if !on then Pair(x, 4) else Pair(255 +% 1, 3)
  return a.front, b.front, a.back
""", [c.c_uint8, c.c_bool])
        assert observe(fn, 7, True) == (0, 0, 3)
        assert observe(fn, 7, False) == (7, 7, 4)
        self.check_framed("sourceProgram")

    def test_nested_choice_can_name_variant_families_on_opposite_arms(self):
        fn = self.export("""variant Cell<A> = Wrap value:A derive copy forget
fn item<I>(val x:Cell<I>):I
  match x
    Wrap(v) => return v
pub fn caller(x:u8, on:bool):word
  z := if on then Cell.Wrap(Wrap(Cell.Wrap(Wrap(x)))) else Wrap(Cell.Wrap(Wrap(Cell.Wrap(255 +% 1))))
  return item(item(item(item(z)))).bits
""", [c.c_uint8, c.c_bool], outputs=1)
        assert observe(fn, 7, True) == (7,)
        assert observe(fn, 7, False) == (0,)
        self.check_framed("sourceProgram")

    def test_both_arms_supply_widths_through_alternating_record_names(self):
        fn = self.export("""record Cell<T> value:T derive copy forget
pub fn caller(x:u8,on:bool):word
  row := if on then Cell(.(Cell(.(u16(511))))) else .(Cell(.(Cell(x +% 1))))
  return row.value.value.value.value.bits
""", [c.c_uint8, c.c_bool], outputs=1)
        assert observe(fn, 255, True) == (511,)
        assert observe(fn, 255, False) == (0,)
        self.check_framed("sourceProgram")

    def test_choice_defaults_each_variant_field_inside_an_array(self):
        for last, expected in [(1, 1), (-1, 2**64 - 1)]:
            fn = self.export(f"""variant Pair<A,B> = Item front:A back:B | Empty derive copy forget
record Box<T> rows:T[1] derive copy forget
pub fn caller(x:u8, phase:word):word
  z := if phase == 0 then Box([.Item(x,2)]) else (
    if phase == 1 then Box([Pair.Item(3,1)]) else Box([Pair.Item(255 +% 1,{last})]))
  match z.rows[0]
    Item(a,b) => return a.bits +% b.bits
    Empty => return 33
""", [c.c_uint8, WORD], outputs=1)
            assert observe(fn, 7, 0) == (9,)
            assert observe(fn, 7, 1) == (4,)
            assert observe(fn, 7, 2) == (expected,)
            self.check_framed("sourceProgram")

    def test_each_choice_arm_can_supply_the_wider_field(self):
        fn = self.export("""record Pair<A,B> front:A back:B derive copy forget
codes Price columns amount:u8
  At 255
pub fn caller(x:u8,on:bool) -> first second price:word
  row := if on then Pair(x +% 1,word(301)) else Pair(Price::At.amount +% 1,x +% 1)
  quote := if on then .(Price::At.amount,1) else Pair(x +% 1,1)
  return row.front,row.back,quote.front
""", [c.c_uint8, c.c_bool], outputs=3)
        assert observe(fn, 255, True) == (0, 301, 255)
        assert observe(fn, 255, False) == (256, 0, 0)
        self.check_framed("sourceProgram")

    def test_anonymous_case_fills_a_nested_worker_input(self):
        source = """record Row<A,B> cost:A fee:B derive copy forget
fn front<A,B>(row:Row<A,B>):A => row.cost
variant Fare<A,B> = Full cost:A fee:B | Just cost:A derive copy forget
pub fn caller(x:i16):word
  fares := [.Full(u8(1),u8(7)),Fare.Just(front(Row(.(x),u8(7))) +% 1)]
  match fares[1]
    Full(v,n) => return 99
    Just(v) => return word(v)
"""
        fn = self.export(source, [c.c_int16], outputs=1)
        assert observe(fn, 255) == (0,)
        assert observe(fn, 7) == (8,)
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("u8(1)", "1"))
        self.assert_rejected([VIVE, "check", self.source], "needs an expected")

    def test_variant_elements_share_field_widths(self):
        fn = self.export("""variant Sample<A,B> = Low first:A second:B | High first:A second:B derive copy forget
pub fn caller(x:u8,which:word) -> left right:word
  rows := [Sample.Low(x +% 1,word(301)), .High(word(256),x +% 1)]
  match rows[which]
    Low(a,b) => return a,b
    High(a,b) => return a,b
""", [c.c_uint8, WORD], outputs=2)
        assert observe(fn, 255, 0) == (0, 301)
        assert observe(fn, 255, 1) == (256, 0)
        self.check_framed("sourceProgram")

    def test_repeated_field_shares_nested_widths(self):
        fn = self.export("""record Both<A,B> front:A back:B derive copy forget
record Ticket<T> cells:Both<T,T> derive copy forget
fn align<T,U>(pair:Both<T,U>,peer:T):T => pair.front
pub fn caller(x:u8,y:word) -> a b c d e:word
  p := Ticket(Both(Both(x +% 1,1),Both(y,2)))
  q := Ticket(Both([x +% 1],[y]))
  held := q.cells.back
  aligned := align(Both([x],1),held)
  return p.cells.front.front,p.cells.back.front,q.cells.front[0],held[0],aligned[0]
""", [c.c_uint8, WORD], outputs=5)
        assert observe(fn, 255, 301) == (0, 301, 0, 301, 255)
        self.check_framed("sourceProgram")

    def test_contextual_choice_supplies_a_signed_field_default(self):
        fn = self.export("""record Pair<A,B> front:A back:B derive copy forget
pub fn caller(x:u8, phase:word) -> front back:word
  a := if phase == 0 then .(255 +% 1, -1) else if phase == 1 then Pair(x, 2) else .(3, 4)
  return a.front, a.back.bits
""", [c.c_uint8, WORD], outputs=2)
        assert observe(fn, 7, 0) == (0, 2**64 - 1)
        assert observe(fn, 7, 1) == (7, 2)
        assert observe(fn, 7, 2) == (3, 4)
        self.check_framed("sourceProgram")

    def test_selected_element_supplies_completed_field_types(self):
        fn = self.export("""record Pair<A,B> front:A back:B derive copy forget
record Box<T> item:T derive copy forget
fn read<A,B>(a:Pair<A,B>,b:Pair<A,B>):A => a.front
fn last<T>(a:T,b:T):T => b
pub fn caller(x:u8) -> wrapped bits:word
  a := read([Pair(x,1),.(255 +% 1,-1)][1], Pair(x,i16(2)))
  b := last(Box(Pair(x,2)), Box([Pair(x,1),.(0,1.25)][1]))
  return a,b.item.back.bits
""", [c.c_uint8], outputs=2)
        assert observe(fn, 7) == (0, 0x3FF4000000000000)
        self.check_framed("sourceProgram")

    def test_computed_field_supplies_nominal_arguments(self):
        value = "key"
        for _ in range(12):
            value = f"[Box({value})][0].value"
        fn = self.export(f"""record Key<P,T> item:T derive copy forget
record Box<P,T> value:Key<P,T> derive copy forget
fn pick<P:float>(tag:Key<P,word>, x:P):P => x
pub fn caller(n:word) -> wrapped bits original:word
  key:Key<f32,word> := .(n)
  tag := if n != 0 then {value} else key
  f := pick(tag, 16777217.0)
  return word(tag.item +% 1), f.bits, tag.item
""", [c.c_uint64])
        assert observe(fn, 0) == (1, 0x4B800000, 0)
        assert observe(fn, (1 << 64) - 1) == (0, 0x4B800000, (1 << 64) - 1)
        self.check_framed("sourceProgram")

    def test_selection_fixes_the_width_of_its_producer(self):
        source = """record Row<A,B> first:A tag:B derive copy forget
fn front<A,B>(row:Row<A,B>):A => row.first
pub fn caller(n:u8) -> field indexed called:word
  a := front(Row(.(n) +% Row(255 +% 1, n).first, n))
  b := ((if n == 0 then 1 else .(n)) +% [255 +% 1][0]).bits
  c := n +% front(Row(255 +% 1, n))
  return a, b, c
"""
        fn = self.export(source, [c.c_uint8])
        assert observe(fn, 7) == (263, 263, 7)
        assert observe(fn, 0) == (256, 257, 0)
        self.check_framed("sourceProgram")
        self.source.write_text(source.replace("n +% front(", ".(n) +% front("))
        self.assert_rejected([VIVE, "check", self.source], "needs an expected")

    def test_arithmetic_for_a_bound_worker_reads_the_selected_width(self):
        fn = self.export("""record Row<A,B> first:A tag:B derive copy forget
fn fee<T>(x:T):word => 0
fn wide(x:word):word => x
fn narrow(x:u8):word => 17
bind fee<word> wide
bind fee<u8> narrow
pub fn caller(n:u8) -> a b:word
  return fee(Row(1,n).first +% n), fee(n +% [1][0])
""", [c.c_uint8], outputs=2)
        assert observe(fn, 255) == (256, 256)
        self.check_framed("sourceProgram")

    def test_identical_open_records_take_an_enclosing_peers_width(self):
        fn = self.export("""record Box<T> item:T derive copy forget
fn step<T:integer>(x y:T):T => x +% y
fn keep<T>(x y:T):T => x
pub fn caller() -> wide narrow:word
  seed:u8 := 1
  a := keep(Box(step(255,1)),Box(0))
  b := keep(keep(Box(step(255,1)),Box(0)),.(seed))
  return a.item, word(b.item)
""", [], outputs=2)
        assert observe(fn) == (256, 0)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_nested_aliases_leave_literal_widths_open(self):
        digits = "255"
        for _ in range(18):
            digits = f"plus(1, {digits})"
        fn = self.export(f"""type Same<T> = T
fn plus<T:integer>(a b:T):T => a +% b
fn add<T:integer>(a b:Same<T>):Same<T> => a +% b
pub fn caller(n:u8) -> first narrow last:word
  a := add(1, {digits})
  b := add(n, add(1, {digits}))
  c := plus(n, add<word>(1, 255))
  s := plus(i8(-120), (if n == 0 then add(-1, -128) else add(-128, -1)))
  d := if n == 0 then n else add(1, 255)
  if n == 0
    return a, b, c
  return d, b, s.bits
""", [c.c_uint8])
        assert observe(fn, 0) == (274, 18, 256)
        assert observe(fn, 250) == (0, 12, 7)
        self.check_framed("sourceProgram")

    def test_an_alias_matches_each_occurrence_of_a_shared_parameter(self):
        fn = self.export("""record Pair<A,B> left:A right:B derive copy forget
type Reverse<A,B> = Pair<B,A>
record Row<T> peers:Pair<T[1],T> derive copy forget
pub fn caller(x:u8) -> left right:word
  row := Row(Reverse([Pair(255 +% 1,x)],Pair(x,255 +% 1)))
  return row.peers.left[0].left.bits,row.peers.right.right.bits
""", [c.c_uint8], outputs=2)
        assert observe(fn, 17) == (0, 0)
        self.check_framed("sourceProgram")

    def test_nested_aliases_keep_the_nominal_argument_order(self):
        fn = self.export("""record Tag<P,Q> code:u8 derive copy forget
type Flip<Q,P> = Tag<P,Q>
type Byte = Flip<u8,u16>
type Row = Byte[1]
record Box<T> item:T derive copy forget
record Inner<I> box:Box<I> derive copy forget
type Line<P,Q> = Box<Tag<P,Q>[1]>
fn step<P:integer,Q:integer>(x:Tag<P,Q>, a:P, b:Q):word
  return word(a +% 1) +% word(b +% 1) +% x.code
fn nested<P:integer,Q:integer>(r:Box<Line<P,Q>>, a:P, b:Q):word
  return step(r.item.item[0], a, b)
fn at<P:integer,Q:integer>(xs:Tag<P,Q>[], a:P, b:Q):word => step(xs[0], a, b)
pub fn caller(n:u8) -> items boxed other:word
  xs:Row := [.(n)]
  row := Inner(Box(xs))
  deep := Box(row.box)
  different:Tag<word,word> := .(n)
  return at(xs[..], 65535, 255), nested(deep, 65535, 255), step(different, 65535, 255)
""", [c.c_uint8])
        for n in (7, 255):
            assert observe(fn, n) == (n, n, 65536 + 256 + n)
        self.check_framed("sourceProgram")

    def test_an_exclusive_subrange_fixes_the_worker_input_width(self):
        fn = self.export("""fn next<I:integer>(edit child:mutslice<I>, n:I):I
  child[0] = n
  return n +% 1
type Tail<I> = mutslice<I>
fn relay<I:integer>(edit child:Tail<I>, n:I):I
  return next(edit child[..], n)
fn tail(edit child:mutslice<u16>, n:u8):u16
  return relay(edit child[1,1], n)
pub fn caller() -> answer first second:word
  using xs := buffer.init<u16>(2)
  buffer.put(xs, u16(7))?
  buffer.put(xs, u16(8))?
  y := tail(edit xs[..], 255)
  return y, xs[0], xs[1]
""", [])
        assert observe(fn) == (256, 7, 255)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_a_field_or_loan_fixes_the_width_of_a_narrower_input(self):
        fn = self.export("""type Same<I> = I
record Box<T> value:T derive copy forget
fn keep<T>(x y:T):T => x
fn id<T>(x:T):T => x
fn next<I:integer>(n:I, tag:&Same<I>):I => n +% 1
fn step<I:integer>(box:Box<I>, n:Same<I>):I => n +% 1
fn part<W>(xs:W[]):W[]@xs => xs[..]
fn delta<I:integer,W>(n:I, box:Box<I>, cut whole:view<W>):word
  return (n -% box.value).bits +% whole.len -% cut.len
pub fn caller() -> nested cell item fresh:word
  k:word := 1
  n := u16(65535)
  box:Box<word> := Box(1)
  x := keep(next(u16(65535), k), 0)
  y := [next(n, id(k)), u16(1)]
  z := step(id(box), n)
  guard delta(n, Box(u8(1)), part(y[..1]), y) == 65535
  return x, y[0], z, step(Box(u8(1)), u16(255))
""", [], outputs=4)
        assert observe(fn) == (65536, 65536, 65536, 256)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_implicit_borrow_keeps_the_type_inside_a_loan_alias(self):
        fn = self.export("""type Loan<V> = &V
fn extent<V>(tag:Loan<V>):word => sizeof<V>()
fn read<I:integer>(v:Loan<I>):I => v
pub fn caller() -> scalar item pair:word
  k:u8 := 1
  xs:u8[2] := [1,2]
  r:u8 := read(read(255 +% 1))
  guard r == 0
  guard extent(k) == extent(&k)
  return extent(k), extent(&xs[0]), extent(xs)
""", [])
        assert observe(fn) == (1, 1, 2)
        self.check_framed("sourceProgram")

    def test_float_intrinsics_preserve_the_argument_precision(self):
        fn = self.export("""type Sample<F> = F
fn fused<F:float>(x:Sample<F>):F => fma(2, 4, x)
pub fn caller(bits:word) -> root fused_bits raw:word
  x := Sample<f32>(f32.from_bits(bits))
  return sqrt(x).bits, fused(x).bits, x.bits
""", [WORD])
        assert observe(fn, 0x41100000) == (0x40400000, 0x41880000, 0x41100000)
        assert observe(fn, 0x80000000) == (0x80000000, 0x41000000, 0x80000000)
        assert observe(fn, 0x7FA12345)[2] == 0x7FA12345
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_resident_reads_keep_the_element_arguments(self):
        fn = self.export("""type Rows<I> = buffer<I>
type Ticket<I> = destination<I>
fn fill<I>(out:&destinations<I>, take dst:Ticket<I>@out, n:I)
  tag := n
  slots.fill(out, dst, tag)
fn bump<I:integer>(x:I, n:I):I => if x == 1 then n +% 1 else n
fn peek<I:integer>(x:&I, n:I):I => bump(x, n)
fn cut(edit rows:mutslice<u8>):word
  row := rows[..][0]
  guard peek(&rows[0,1][0], 255) == 0
  return bump(row, 255)
pub fn caller() -> loan value taken:word
  x:u8 := 1
  rows:Rows<u8> := buffer.init<u8>(1)
  using on fail rows
    buffer.put(rows, x)?
    guard cut(edit rows[..]) == 0
  compact.open(cur, rows)
  using cur
  compact.keep(cur, compact.next(cur))?
  a := [peek(compact.last(cur), 255), u16(1)]
  n := bump(compact.last(cur), 255)
  let pool:destinations<u8>
  slots.prepare(pool, 1)?
  out := &pool
  if try slots.claim(ticket, out, 0)
    fill(out, move ticket, 1)
  slots.finish(table, pool)
  using table
  return a[0], n, bump(slots.take(table, 0), 255)
""", [])
        assert observe(fn) == (0, 0, 0)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_copies_and_edits_keep_the_element_arguments_of_a_cut(self):
        fn = self.export("""fn bump<I:integer>(x:&I, n:I):I => if x == 7 then n +% 1 else n
fn write<I:integer>(edit x:I, n:I):I
  x = 3
  return n +% 1
pub fn caller() -> copied cut edited:word
  xs:u8[2] := [3,7]
  row := xs[1..][0]
  slice.open(view, xs, 1, 1)?
  borrowed := &view[0]
  dup(copy, borrowed)
  drop(borrowed)
  drop(view)
  guard bump(&xs[1], 255) == 0
  edit.call(write, xs, 1, 255, n)?
  guard xs[1] == 3
  return bump(copy, 255), bump(row, 255), n
""", [])
        assert observe(fn) == (0, 0, 0)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_static_integer_peers_use_the_promoted_width(self):
        fn = self.export("""type Value<I> = I
type Plain = u8
type Half = Value<u16>
fn extent<I>(x:Value<I>):word => sizeof<I>()
pub fn caller() -> direct frozen branch first value:word
  static sum := Plain(2) +% Half(65535)
  static selected := if true then Plain(2) else Half(4)
  static prior := Value<u8>(1) +% Plain(2)
  n := extent(Plain(2) +% Half(65535))
  return n, extent(sum), extent(selected), extent(prior), sum
""", [], outputs=5)
        assert observe(fn) == (2, 2, 2, 1, 1)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_borrowed_computed_input_fixes_the_result_before_promotion(self):
        fn = self.export("""fn id<T>(x:T):T => x
fn keep<T>(a b:T):T => a
fn narrow<I:integer>(tag:&I, n:I):I => if tag == 0 then n else n +% 1
pub fn caller(p:bool) -> item arm fixed:word
  x:u8 := 1
  y:u8 := 0
  vals := [narrow(id(x), 255), u16(7)]
  chosen := keep(narrow(if p then x else y, 255), u16(1))
  wide := narrow(u16(x), u16(255))
  return vals[0], chosen, wide
""", [c.c_bool])
        assert observe(fn, True) == (0, 0, 256)
        assert observe(fn, False) == (0, 255, 256)
        self.check_framed("sourceProgram")

    def test_aggregate_arguments_fix_the_width_before_a_wider_destination(self):
        fn = self.export("""type Items<I> = I[2]
type Range<I> = I[]
record Box<T> item:T derive copy forget
type Row<I> = Box<I>
fn at<I:integer>(xs:Range<I>, y:I):I => I(xs[0]) +% y
fn step<I:integer>(x:Box<I>):I => I(x.item) +% 1
fn replace<I:integer>(edit xs:mutview<I>, y:I):I
  xs[0] = 7
  return y +% 1
pub fn caller(n:u8) -> prefix changed boxed:word
  items:Items<u8> := [n,n]
  row:Row<u8> := Box(n)
  r:word := replace(edit items[1..], 255)
  return at(items[..1], 1), r +% items[1], step(row)
""", [c.c_uint8])
        assert observe(fn, 255) == (0, 7, 0)
        assert observe(fn, 23) == (24, 7, 24)
        self.check_framed("sourceProgram")

    def test_projected_alias_arguments_survive_nested_construction(self):
        fn = self.export("""record Tag<I> on:bool derive copy forget
record Box<T> value:T derive copy forget
type Row<I> = Box<Tag<I>>
type Rows<I> = Row<I>[1]
fn id<T>(x:T):T => x
fn next<I:integer>(tag:Tag<I>, n:I):I => if tag.on then n +% 1 else n
pub fn caller(flag:bool) -> direct nested projected:word
  tag:Tag<u8> := .(flag)
  pair := [.(true), id(tag)]
  box := Box([tag])
  rows:Rows<u8> := [Box(tag)]
  return next(pair[1], 255), next(box.value[0], 255), next(rows[0].value, 255)
""", [c.c_bool])
        assert observe(fn, True) == (0, 0, 0)
        assert observe(fn, False) == (255, 255, 255)
        self.check_framed("sourceProgram")

    def test_inferred_elements_and_fields_read_shared_scalars(self):
        fn = self.export("""record Pair<T> left right:T derive copy forget
fn tick(edit n:i8):i16
  n = n +% 1
  return n
fn read<F:float>(x:&F, k:word):F
  row := [x, 1.00000005960464477539062500001]
  return row[k]
pub fn caller(x:f32, a:i8) -> before after bits:word
  n := a
  held := &n
  p := Pair(held, tick(edit n))
  return p.left.bits, p.right.bits, read(&x, word(a == 127)).bits
""", [c.c_uint32, c.c_int8])
        assert observe(fn, 0x7fa12345, -128) == (WORD(-128).value, WORD(-127).value, 0x7fa12345)
        assert observe(fn, 0, 127) == (127, WORD(-128).value, 0x3f800001)
        self.check_framed("sourceProgram")

    def test_inferred_integer_fields_and_elements(self):
        fn = self.export("""record Pair<T> left right:T derive copy forget
variant Item<T> = End | Both a b:T derive copy forget
pub fn caller(x:u8, y:u16) -> pair row branch:word
  p := Pair(x, u16(y))
  r := [u16(y), x]
  v := Item.Both(x +% 1, u16(y))
  match v
    End => fail
    Both(a, b) => return word(p.left +% p.right), word(r[0] +% r[1]), word(a +% b)
""", [c.c_uint8, c.c_uint16])
        assert observe(fn, 255, 1) == (256, 256, 1)
        assert observe(fn, 255, 65535) == (254, 254, 65535)
        self.check_framed()

    def test_static_elements(self):
        fn = self.export("""places: word
fn step edit seen, index stop -> x
  seen = seen * 10 + index
  guard index != stop
  return index
fn decimal x y z => x*100 + y*10 + z
fn digits a:word[3] n -> count order
  return n, decimal(static for i in ..3 => a[i])
pub fn caller stop -> seen count order
  seen = 0
  on fail return seen 88 99
  let v0 v1 v2:word
  static expand i, n in [2 3 1]
    v{i} = n
  static for size in [3]
    count, order = digits([static for i in 0..size
      => step(edit seen, v{i}, stop)], size)
""", [WORD])
        assert observe(fn, 0) == (231, 3, 231)
        assert observe(fn, 3) == (23, 88, 99)
        self.check_framed()

    def test_float_parameter_in_an_array_initializer(self):
        fn = self.export("""record Block<T> samples:T[2] derive copy forget
fn sample<T:float>(i:word):word
  block:Block<T> := Block(..0)
  return block.samples[i].bits
pub fn caller(i:word) -> small large:word
  on fail return 7, 9
  return sample<f32>(i), sample<f64>(i)
""", [WORD])
        assert observe(fn, 1)[:2] == (0, 0)
        assert observe(fn, 2)[:2] == (7, 9)
        self.check_framed("sourceProgram")

    def test_array_constructor(self):
        source = """places: word
type Pair<T> = T[2]
record Sample values:Pair<u16> derive copy forget
fn next(edit visits, x):word
  visits += 1
  return x
fn replace edit out:Sample edit visits, first second
  out.values = [u16(next(edit visits, first)), u16(next(edit visits, second))]
fn initial() -> values:Pair<u16>
  return [7 9]
pub fn caller(first second) -> seen left right
  out:Sample := .(initial())
  visits := 0
  invoke replace out visits first second else done
  done:
  return visits, word(out.values[0]), word(out.values[1])
"""
        fn = self.export(source, [WORD, WORD])
        assert observe(fn, 3, 5) == (2, 3, 5)
        assert observe(fn, 65536, 5) == (1, 7, 9)
        assert observe(fn, 3, 65536) == (2, 7, 9)
        self.check_framed()

        bad = self.work / "bad.vive"
        for initializer in ("[7]", "[7 9 0]", ".(7 ..)", "[static for i in ..3 => i]"):
            bad.write_text(source.replace("[7 9]", initializer))
            self.assert_rejected([VIVE, "check", bad], "requires 2 positional elements")

    def test_array_elements_share_a_family_and_field_width(self):
        fn = self.export("""record Pair<Pair,B> front:Pair back:B derive copy forget
fn last<T>(a b:T):T => b
pub fn caller(x:u8) -> first second input chosen:word
  a := [Pair(255 +% 1,3), .(x,4)]
  b := [.(x,4), Pair(255 +% 1,3)]
  picked := last(Pair(x,4),Pair(255 +% 1,3))
  return a[0].front, b[1].front, b[0].front, picked.front
""", [c.c_uint8], outputs=4)
        assert observe(fn, 7) == (0, 0, 7, 0)
        self.check_framed("sourceProgram", "sourceEvaluation")

        self.source.write_text("pub fn caller():word => [.(7)][0].bits\n")
        self.assert_rejected([VIVE, "check", self.source], "needs an expected")

    def test_array_elements_supply_nested_families_and_integer_storage(self):
        fn = self.export("""record Pair<A,B> front:A back:B derive copy forget
record Cell<A> value:A derive copy forget
pub fn caller(x:u8,i:word):word
  rows := [Cell(.(x +% 1,1)), .(.(u16(511),1)), .(Pair(65535 +% 1,1))]
  return rows[i].value.front.bits
""", [c.c_uint8, WORD], outputs=1)
        assert observe(fn, 255, 0) == (0,)
        assert observe(fn, 255, 1) == (511,)
        assert observe(fn, 255, 2) == (0,)
        self.check_framed("sourceProgram")

    def test_contextual_record_ranges_use_declared_fields(self):
        fn = self.export("""record Pair<A,B> fee:word=19 first:A last:B derive copy forget
pub fn caller(first:u8,last:word,on:bool) -> indexed updated total rolled:word
  seed := Pair(first:first,last:last)
  rows := [Pair(first:255 +% 1,last:last), .(..)]
  item := if on then .(..seed,first:255 +% 1) else Pair(..)
  truth := if on then .(..true) else Pair(first:on,last:last)
  fill := if truth.first then .(..1) else Pair(..)
  return rows[0].first, item.first, rows[1].fee +% item.last, (fill.first +% 255).bits
""", [c.c_uint8, WORD, c.c_bool], outputs=4)
        assert observe(fn, 7, 21, True) == (0, 0, 40, 0)
        assert observe(fn, 7, 21, False) == (0, 7, 40, 6)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_inferred_array(self):
        source = """pub fn caller(i:word) -> x y n:word
  value := u16(42)
  row := [4 value]
  matrix := [row, [7 19]]
  ids := [5 8]
  on fail return ..0
  return word(matrix[0][i]), word(matrix[1][i]), ids[i]
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 0) == (4, 7, 5)
        assert observe(fn, 1) == (42, 19, 8)
        assert observe(fn, 2) == (0, 0, 0)
        self.check_framed()

        bad = self.work / "bad.vive"
        for values, reason in [("[i u64(4)]", "Convert the operands to one integer type"), ("[]", "at least one element")]:
            bad.write_text(source.replace("[4 value]", values))
            self.assert_rejected([VIVE, "check", bad], reason)

    def test_owned_array(self):
        (self.work / "bins.vive").write_text("""places: word
pub opaque mobile record Bin read items:buffer<word> read total:word derive zero(total:7)
pub record Wrap<T> bin:T derive copy forget
pub type Row = Wrap<Bin>
pub fn add(edit entry:Row, value:word)
  place row = entry.bin
  buffer.reserve row.items 1 ?
  fresh := value
  buffer.put row.items fresh ?
  row.total += value
  guard (value & 1) != 0
""")
        fn = self.export("""import "bins.vive" (Row, add)
type Trio<T> = T[3]
pub fn caller(index value probe:word) -> ok total count:word
  using rows:Trio<Row> := ..0
  accepted := 0
  on fail return 0, rows[probe].bin.total, rows[probe].bin.items.len
  if try `add`(edit rows[index], value)
    accepted = 1
  return accepted, rows[probe].bin.total, rows[probe].bin.items.len
""", [WORD, WORD, WORD])
        for index, value in ((0, 3), (1, 2), (2, 5), (3, 5)):
            for probe in range(3):
                edited = int(index == probe)
                expected = (int(index < 3 and value % 2), 7 + value * edited, edited)
                assert observe(fn, index, value, probe) == expected
        self.check_framed()

    def test_corresponding_integer_fields_widen_before_fresh_storage(self):
        source = """record Row<A,B> price:A peer:B derive copy forget
fn sum<I:integer>(r:Row<I,I>):I => r.price +% r.peer
fn crossed<A:integer,B:integer>(s:Row<A,B>, t:Row<B,A>):word => word(s.price +% t.peer)
fn bill<I:integer,U>(s:Row<I,U>, v:I):word => word(s.price +% v)
fn lend<I:integer,U>(s:Row<I,U>,v:&I):&I@v => &v
fn hold<T>(x:&T):&T@x => &x
pub fn caller(p:u8) -> first second third fourth held fresh:word
  q := u16(512)
  a := sum(Row(p +% 1,q))
  b := crossed(Row(p,q),Row(q,q))
  c := sum(.(true,q))
  d := bill(Row(p +% 1,true),u16(512))
  loan := hold(&p)
  wide := lend(Row(hold(&p),true),&q)
  e := bill(Row(wide,true),loan)
  f := bill(.(.(255),true),hold(&p))
  return word(a), b, word(c), d, e, f
"""
        fn = self.export(source, [c.c_uint8], outputs=6)
        assert observe(fn, 255) == (512, 767, 513, 512, 767, 254)
        self.check_framed("sourceProgram")
        fixed = self.work / "fixed.vive"
        fixed.write_text(source.replace("a := sum(Row(p +% 1,q))", "r := Row(p,q)\n  a := sum(r)"))
        self.assert_rejected([VIVE, "check", fixed], "matches both 'u8' and 'u16'")
        live = self.work / "live.vive"
        live.write_text(source.replace("  e := bill", "  q = 0\n  e := bill"))
        self.assert_rejected([VIVE, "check", live], "live read")

    def test_each_occurrence_of_a_shared_type_supplies_fields(self):
        for left, right in [("x.bits", "1"), ("1", "-1")]:
            fn = self.export(f"""record Item<A,B> front:A back:B derive copy forget
record Pair<T> items:Item<T,T> derive copy forget
fn first<T>(head:T, tail:T[1]):T => head
pub fn caller(x:u8) -> same split mark:word
  row := if x != 0 then Pair(Item(Item(255 +% 1, {left}), Item(x, {right}))) else (
    Pair(Item(Item(3, 1), Item(0, 1))))
  part := first(Item(255 +% 1, x.bits), [.(x, 1)])
  return row.items.front.front.bits, part.front.bits, part.back
""", [c.c_uint8])
            assert observe(fn, 7) == (0, 0, 7)
            assert observe(fn, 0) == (3, 0, 0)
            self.check_framed("sourceProgram")

    def test_projected_field_selects_the_forwarded_worker(self):
        fn = self.export("""record Cell<T> amount:T derive copy forget
fn bill<T:integer>(v:T,edit paid:word) -> a b:T
  paid = T.bit_width
  return v,v
pub fn caller(k q:bool):word
  paid := 0
  x := u8(1)
  let a b:word
  a b = match k
    false => x,(if q then x else Cell(17).amount)
    true => bill(4,edit paid)
  return paid *% 100 +% a +% b
""", [c.c_bool, c.c_bool], outputs=1)
        assert observe(fn, True, False)[0] == 6408
        assert observe(fn, False, False)[0] == 18
        self.check_framed("sourceProgram")

    def test_choices_keep_the_calculation_width_for_projected_predicates(self):
        fn = self.export("""record Row<A,B> amount:A tag:B derive copy forget
pub fn caller(p q:bool) -> total reversed inside:word
  on fail return 9,9,9
  n:u8 := (if p then [Row(1,p)][0].tag else 255 +% 1) +% p
  v := u8((Row(1,p).tag != false) +% (if p then [Row(1,p)][0].tag else 255 +% 1))
  return n, v, u8(0) in (if q then [Row(1,p)][0].tag else 255 + 1)..=u8(7)
""", [c.c_bool, c.c_bool])
        self.assertEqual(observe(fn, True, True), (2, 2, 0))
        self.assertEqual(observe(fn, False, True), (0, 0, 1))
        self.assertEqual(observe(fn, False, False), (9, 9, 9))
        self.check_framed("sourceProgram")

    def test_predicates_leave_the_integer_width_open_in_extrema(self):
        body = """record Row<A,B> amount:A tag:B derive copy forget
fn first<A,B>(row:Row<A,B>):A => row.amount
fn id<T>(v:T):T => v
pub fn caller(x:i16) -> lesser wrapped selected:word
  on fail return 99,0,0
  p := x > 0
  a := min(first(Row(.(x),f64(1.0))), [Row(1,p)][0].tag, u8(7))
  b := max(max([Row(1,p)][0].tag, !p), 7, u8(x))
  c := min(first(id(.(255 +% 1, u8(1)))), p, u8(2))
  return a.bits, (b +% 255).bits, c.bits
"""
        fn = self.export(body, [c.c_int16], outputs=3)
        self.assertEqual(observe(fn, 0), (0, 6, 0))
        self.assertEqual(observe(fn, 12), (1, 11, 0))
        self.assertEqual(observe(fn, 300), (99, 0, 0))
        self.check_framed("sourceProgram")
        for typed, untyped in [("u8(7)", "7"), ("u8(x)", ".(x)")]:
            self.source.write_text(body.replace(typed, untyped))
            self.assert_rejected([VIVE, "check", self.source], ".(...)")

        for ty, number in (("u8", -1), ("i8", -129)):
            self.source.write_text(f"pub fn caller(p:bool,x:{ty}):word\n  y := min(p,{number},x)\n  return y.bits\n")
            self.assert_rejected([VIVE, "check", self.source], ":2:14:", "negative min operand", ty, "signed type")

    def test_shifted_predicates_leave_the_width_open(self):
        body = """record Row<T,V> amount:T tag:V derive copy forget
fn first<T,V>(row:Row<T,V>):T => row.amount
fn id<T>(v:T):T => v
fn count(x:u8):u8 => x
pub fn caller(k:word) -> selected plain:word
  on fail return 99,0
  p := k > 0
  a := max(first(Row(.(k),true)), p <<% 8, u8(9))
  b := id(first(Row(p << count(.(k)),true)))
  return a.bits,b.bits
"""
        fn = self.export(body, [WORD], outputs=2)
        self.assertEqual(observe(fn, 12), (12, 4096))
        self.assertEqual(observe(fn, 300), (99, 0))
        self.check_framed("sourceProgram")
        self.source.write_text(body.replace("u8(9)", "9"))
        self.assert_rejected([VIVE, "check", self.source], ".(...)")

    def test_extrema_use_late_peers_in_nested_fields(self):
        fn = self.export("""record Row<A,B> amount:A tag:B derive copy forget
fn first<A,B>(row:Row<A,B>):A => row.amount
pub fn caller(x:i8 p:u8) -> early late rounded:word
  a := max(first(Row(.(x),u8(1))), 255 +% 1, p)
  b := max(p, 255 +% 1, first(Row(.(x),u8(1))))
  c := max(first(Row(.(x),u8(1))), 16777217.0, f32(1.0))
  return a.bits, b.bits, word(c)
""", [c.c_int8, c.c_uint8], outputs=3)
        self.assertEqual(observe(fn, 6, 1), (6, 6, 16777216))
        self.assertEqual(observe(fn, 1, 3), (3, 3, 16777216))
        self.check_framed("sourceProgram")

    def test_choice_widens_each_occurrence_of_a_nested_field(self):
        fn = self.export("""record Trio<A,B,C> l:A r:B spare:C derive copy forget
record Bill<A,B> row:Trio<A,A,B> derive copy forget
pub fn caller(x:u8):word
  z := if x != 0 then Bill(.(x +% 1, word(512), 1)) else Bill(.(x, word(257), 1))
  return z.row.l +% z.row.r
""", [c.c_uint8], outputs=1)
        assert observe(fn, 255) == (512,)
        assert observe(fn, 0) == (257,)
        self.check_framed("sourceProgram")

    def test_numeric_fields_keep_their_width_when_a_spare_defaults(self):
        fn = self.export("""record Trio<A,B,C> l:A r:B spare:C derive copy forget
record Bill<A,B> row:Trio<A,A,B> derive copy forget
record Slot<T> value:T derive copy forget
record Split<A,B> row:Trio<A,B,word> peer:Slot<A> derive copy forget
fn cost<A,B>(row:Trio<A,A,B>):B => row.spare
fn lent<A,B>(row:&Trio<A,A,B>):B => row.spare
fn id<T>(value:T):T => value
pub fn caller(x:u8) -> repeated narrow wide offered inferred wrapped joined:word
  a := Bill(Trio(255 +% 1, x, 1))
  b := Split(Trio(255 +% 1, 255 +% 1, x.bits), Slot(x))
  c:u8 := cost(Trio(x, x, 255 +% 1))
  peers := [cost(Trio(x, x, 255 +% 1)), x]
  delta := if x != 0 then cost(Trio(x, x, -128)) else i8(1)
  picked := [lent(id(.(x,x,.(x)))), lent(id(.(x,x,u8(249))))]
  return a.row.l.bits, b.row.l.bits, b.row.r.bits, c.bits, peers[0].bits, (delta -% 1).bits, (picked[0] +% picked[1]).bits
""", [c.c_uint8], outputs=7)
        self.assertEqual(observe(fn, 7), (0, 0, 256, 0, 0, 127, 0))
        self.check_framed("sourceProgram")

    def test_selected_field_uses_the_word_destination(self):
        fn = self.export("""record Row<A,B> amount:A tag:B derive copy forget
fn first<A,B>(row:Row<A,B>):A => row.amount
pub fn caller(x:i8, flag:word):word
  on fail return 91
  amount:word := if flag != 0 then first(Row(.(x), 2)) else 0
  return amount
""", [c.c_int8, WORD], outputs=1)
        assert observe(fn, 7, 1) == (7,)
        assert observe(fn, -1, 0) == (0,)
        assert observe(fn, -1, 1) == (91,)
        self.check_framed("sourceProgram")

    def test_result_supplies_only_missing_field_arguments(self):
        fn = self.export("""record Pair<A,B> tag:A count:B derive copy forget
record Frame<T> value:T derive copy forget
fn first<T>(a b:Frame<T>):T => a.value
type Same<T> = T
fn echo<T>(x:T):Frame<Same<T>> => Frame(x)
pub fn caller(p:bool) -> tag count exact widened wrapped:word
  z:Pair<word,u8> := first(Frame(Pair(p, 255 +% 1)), Frame(Pair(word(1), 2)))
  t:Frame<Pair<bool,u8>> := echo(Pair(p, 255 +% 1))
  w:Pair<word,u8> := first(Frame(.(word(7), 255 +% 1)), Frame(Pair(p, u8(9))))
  return z.tag, z.count, t.value.count, w.tag, w.count
""", [c.c_bool], outputs=5)
        assert observe(fn, True) == (1, 0, 0, 7, 0)
        self.check_framed("sourceProgram")
        original = self.source.read_text()
        conflict = original.replace("word(1)", "1")
        wider = original.replace("t:Frame<Pair<bool,", "t:Frame<Pair<word,")
        for source in (conflict, conflict.replace("Frame(Pair(", "Frame(.("), wider):
            self.source.write_text(source)
            self.assert_rejected([VIVE, "check", self.source], "bool")

    def test_aggregate_result_cannot_reselect_a_bound_worker(self):
        source = """record Pair<A,B> qty:A rate:B derive copy forget
type Wide = Pair<u16,u16>
fn gate<T>(x:T):T => x
fn low(x:Pair<u8,u16>):Pair<u8,u16> => .(13, x.rate)
fn high(x:Pair<u16,u16>):Pair<u16,u16> => .(31, x.rate)
bind gate<Pair<u8,u16>> low
bind gate<Pair<u16,u16>> high
proc held<T>(v:&T,out?:T) ok(=,out) err(=)
  out = v
pub fn caller(x:u8) -> narrow wide rate:word
  a:Pair<u8,u16> := gate(.(x,1))
  b := gate<Pair<u16,u16>>(Pair(x,1))
  rows:Pair<u8,u16>[1] := held([.(x,65535 +% 1)])
  one:Pair<u8,u16> := held(Pair(x,65535 +% 1))
  return a.qty, b.qty, word(rows[0].rate) + word(one.rate)
"""
        fn = self.export(source, [c.c_uint8], outputs=3)
        self.assertEqual(observe(fn, 3), (13, 31, 0))
        self.check_framed("sourceProgram")
        wider = source.replace("a:Pair<u8,u16>", "a:Wide")
        for conflict in (
            wider, wider.replace("gate(.(", "gate(Pair("),
            source.replace("rows:Pair<u8,u16>", "rows:Wide"),
            source.replace("one:Pair<u8,u16>", "one:Wide"),
        ):
            self.source.write_text(conflict)
            self.assert_rejected([VIVE, "check", self.source], "Pair<u8,u16>")

    def test_view_of_a_returned_array_keeps_the_worker_width(self):
        source = """type One<I> = I[1]
fn issue<I>(x:I):One<I> => [x]
fn convert<I:integer,J:integer>(x:I):One<J> => [J(x)]
fn relay<T>(x:T):T => x
fn gate<T>(x:T):T => x
fn paid(x:One<u16>):One<u16> => [42]
bind gate<One<u16>> paid
fn read(xs:view<u16>):word => word(xs[0])
fn byte(xs:bytes):word => word(xs[0])
pub fn caller(x:u8) -> paid open octet mixed converted:word
  choice := read(gate(if x == 3 then relay([1]) else [1]))
  widened := read(convert(x))
  return read(gate([u16(x)])), read(issue(65535 +% 1)), byte(issue(255 +% 1)), choice, widened
"""
        fn = self.export(source, [c.c_uint8], outputs=5)
        self.assertEqual(observe(fn, 3), (42, 0, 0, 42, 3))
        self.check_framed("sourceProgram")
        conflict = source.replace("gate([u16(x)])", "gate([x])")
        for view in ("view<u16>", "u16[]"):
            self.source.write_text(conflict.replace("view<u16>", view))
            self.assert_rejected([VIVE, "check", self.source], "u8")

    def test_view_of_a_choice_receives_elements_at_each_array_length(self):
        fn = self.export("""fn issue<I:integer,J:integer>(x:I):J[1] => [J(x)]
fn first(xs:view<u16>):word => word(xs[0])
fn size<I:integer>(xs:view<I>,hint:I):word => xs.len
pub fn caller(x:u8,p:bool) -> value count:word
  head := first(if p then issue(x) else issue(u8(9)))
  return head, size(if p then [1] else [256,3],u16(0))
""", [c.c_uint8, c.c_bool], outputs=2)
        self.assertEqual(observe(fn, 7, True), (7, 1))
        self.assertEqual(observe(fn, 7, False), (9, 2))
        self.check_framed("sourceProgram")

    def test_choice_checks_overflow_in_an_unread_field(self):
        fn = self.export("""record Item<A,B> cost:A delta:B derive copy forget
record Pair<T> left:T right:T derive copy forget
pub fn caller(edit log:mutbytes, x:u8)
  log[0] = 7
  row := if x != 0 then Pair(Item(255 + 1, -1), Item(2, 1)) else Pair(Item(x, 1), Item(2, 1))
  log[1] = row.right.cost
""", [BYTE, c.c_size_t, c.c_uint8], outputs=0)
        log = (c.c_uint8 * 2)()
        assert not fn(log, 2, 1) and list(log) == [7, 0]
        assert fn(log, 2, 0) and list(log) == [7, 2]
        self.check_framed("sourceProgram")

    def test_checked_constructor(self):
        fn = self.export("""places: word
type Route = range<1,200,u8>
record Header<T> route:Route wrapped:i16 offset:u8 count:T derive copy forget
record Next value:u8 derive copy forget
fn next(edit log:mutbytes, count:i32) -> value:i32
  log[0] += 1
  return count

pub fn caller(edit log:mutbytes, route take_count, base:i8, count:i32) -> a b c
  row:Header<u16> := Header(Route(route), base +% 1, 255 +% 1, if take_count != 0 then u16(next(edit log, count)) else 7)
  return word(row.route) + word(row.offset), row.wrapped.bits, word(row.count)
""", [BYTE, c.c_size_t, WORD, WORD, c.c_int8, c.c_int32])
        log = (c.c_uint8 * 1)()
        assert observe(fn, log, 1, 200, 1, 127, 65535) == (200, (1 << 64) - 128, 65535)
        assert observe(fn, log, 1, 1, 0, 0, -1) == (1, 1, 7)
        assert log[0] == 1
        results = [WORD(19), WORD(23), WORD(29)]
        for route, count, seen in [(201, 3, 1), (1, -1, 2), (1, 65536, 3)]:
            assert not fn(log, 1, route, 1, 0, count, *(c.byref(r) for r in results))
            assert [r.value for r in results] == [19, 23, 29]
            assert log[0] == seen
        self.check_framed()

    def test_constructor_replacement(self):
        fn = self.export("""places: word
record Row first:word last:u8 derive copy forget
fn tick(edit row:Row, value) -> count
  row.first += 1
  return value
fn replace(edit row:Row, value)
  row = .(row.first, u8(tick(edit row, value)))
pub fn caller(value) -> first last accepted
  row := Row(7, 9)
  if try replace(edit row, value)
    return row.first, word(row.last), 1
  return row.first, word(row.last), 0
""", [WORD])
        assert observe(fn, 255) == (7, 255, 1)
        assert observe(fn, 256) == (8, 9, 0)
        self.check_framed()

    def test_variant_payload(self):
        fn = self.export("""variant Token = End | Letter byte:u8 rest:word derive copy forget
fn next(edit n:word):word
  before := n
  n++
  return before
fn read(edit n:word):Token
  return Letter(u8(next(edit n)), next(edit n))
pub fn caller(val n:word) -> at value rest:word
  if !try invoke read(edit n, token) return n 0 0
  match token
    End => fail
    Letter(..) => return n, word(byte), rest
""", [WORD])
        assert observe(fn, 255) == (257, 255, 256)
        assert observe(fn, 256) == (257, 0, 0)
        self.check_framed()

        bad = self.work / "untyped.vive"
        bad.write_text("""variant Token = End | Letter byte:u8
fn read(n:word):word
  item := Letter(n)
  return n
""")
        self.assert_rejected([VIVE, "check", bad], "unknown procedure 'Letter'", "annotate the destination")

    def test_checked_constructor_move(self):
        fn = self.export("""places: word
record Packet input fresh:owner code:u8
fn fresh(x) -> item:owner
  owner.from item x ?
fn wrap(take input:owner, x) -> packet:Packet ! input
  return .(move input, fresh(x), u8(x))
pub fn caller(x) -> a b c
  input:owner := fresh(9)
  let packet:Packet
  let left right:word
  if try invoke wrap(input, x, packet)
    let first second:owner
    let code:u8
    unpack packet first second code
    on fail drop(first, second)
    left, right = first[0], second[0]
    id := word(code)
    drop first, second
    return left, right, id
  on fail drop(input)
  a = input[0]
  drop input
  return a, 0, 0
""", [WORD])
        assert observe(fn, 255) == (9, 255, 255)
        assert observe(fn, 256) == (9, 0, 0)
        self.check_framed()

    def test_unit_update(self):
        fn = self.export("""places: word
arithmetic checked
fn down [wrapping] (edit n)
  n--

record Row value:u8 derive copy forget
fn advance(edit cursor) -> i
  old := cursor
  cursor++
  return old

pub fn caller(start:u8) -> value visits wrap
  rows:Row[1] := ..0
  rows[0].value = start
  cursor := 0
  turn := 0
  down(edit turn)
  on fail goto finish
  rows[advance(edit cursor)].value++
  cursor++
  finish:
  return word(rows[0].value), cursor, turn
""", [c.c_uint8])
        assert observe(fn, 254) == (255, 2, (1 << 64) - 1)
        assert observe(fn, 255) == (255, 1, (1 << 64) - 1)
        self.check_framed()

    def test_checked_update(self):
        fn = self.export("""places: word
record Entry value:u8 next last:u16 derive copy forget
fn advance(edit cursor) -> index
  old := cursor
  cursor += 1
  return old

pub fn caller(value, last:i32) -> a b c
  rows:array<Entry,2> := ..0
  seed:Entry := ..0
  initial := 9
  set seed(last: u16(initial))
  rows[0] = seed
  cursor := 0
  on fail goto finish
  set rows[advance(edit cursor)](value: u8(value), next: rows[0].value +% 1, last: u16(last))
  finish:
  return cursor, word(rows[0].value), (word(rows[0].next) << 16) | word(rows[0].last)
""", [WORD, c.c_int32])
        assert observe(fn, 255, 65535) == (1, 255, 65535)
        assert observe(fn, 23, 65536) == (1, 23, 24 * 65536 + 9)
        assert observe(fn, 254, -1) == (1, 254, 255 * 65536 + 9)
        assert observe(fn, 256, 3) == (1, 0, 9)
        self.check_framed()

    def test_record_comparisons(self):
        fn = self.export("""places: word
record Cell value:word derive forget
fn at(edit calls, i) -> pos
  calls += 1
  return i
pub fn caller i j -> calls same changed
  calls = 0
  on fail return calls 9 9
  rows:Cell[2] := .(Cell(0), Cell(0))
  same = rows[at(edit calls, i)] == rows[at(edit calls, j)]
  rows[1] = Cell(7)
  changed = rows[i] != rows[j]
""", [WORD, WORD])
        assert observe(fn, 0, 1) == (2, 1, 1)
        assert observe(fn, 1, 1) == (2, 1, 0)
        assert observe(fn, 2, 0) == (1, 9, 9)
        assert observe(fn, 0, 2) == (2, 9, 9)
        self.check_framed()


if __name__ == "__main__":
    unittest.main()
