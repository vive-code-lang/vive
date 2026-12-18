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
pub fn caller():word
  x := 0.25
  y := 0.5
"""
        fn = self.export(caller + "  return if .(x) < y then 1 else 0\n", [], outputs=1)
        assert observe(fn) == (1,)
        for body in ("return if .(x) < .(y) then 1 else 0",
                     "a := [.(x), .(y)]\n  return word(a[0])",
                     "return word(Pair(.(x), 0).a)"):
            self.source.write_text(caller + "  " + body + "\n")
            self.assert_rejected([VIVE, "check", self.source], "needs an expected")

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
type Narrow<T> = i8
record Packet<T>
  delta:Narrow<T> = -0x2_f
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
type View<T> = Held
fn hold(p:&Receiver) -> item:View<word>@p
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
        fn = self.export("""type Mark<T> = u8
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
  tag:Mark<f32> := n
  byte:Byte := n
  calls := 0
  a := pick(box(edit calls, tag).item, 16777216.0)
  b := sum(1.0, pick(first(Pair(low:tag, high:1)), 16777216.0))
  c := pick(pack(byte)[index(edit calls)], 255) +% 1
  return a.bits, b.bits, calls +% word(c)
""", [c.c_uint8])
        assert observe(fn, 255) == (0x4B800000, 0x4B800000, 2)
        self.check_framed("sourceProgram")

    def test_scalar_peers_keep_the_first_matching_application(self):
        fn = self.export("""type Base = bool
type Plain = Base
type Flag<P> = bool
type Key<P> = word
type Same<T> = T
fn id<T>(x:T):T => x
fn right<T>(a:Same<T>, b:T):T => b
fn sum<F:float>(a b:F):F => a + b
fn flag<P:float>(tag:Flag<P>, x:P):P => if tag then x else -x
fn pick<P:float>(tag:Key<P>, x:P):P => x
pub fn caller(n:word) -> selected ordered choices:word
  yes:Plain := n != 0
  narrow:Flag<f32> := yes
  wide:Flag<f64> := true
  first := right(yes, narrow)
  second := [id(wide), narrow][1]
  key:Key<f32> := n
  flipped := id(~key)
  third := id(if yes then &flipped else &key)
  a := flag(first, 16777217.0)
  b := flag(second, 16777217.0)
  c := sum(1.0, pick(right(u16(1), (if yes then 1 else third)), 16777216.0))
  d := sum(f32(1.0), pick((if yes then &n else &key), 16777216.0))
  return a.bits, b.bits, c.bits + d.bits
""", [c.c_uint64])
        assert observe(fn, 0) == (0xCB800000, 0xC170000010000000, 0x97000000)
        assert observe(fn, 1) == (0x4B800000, 0x4170000010000000, 0x97000000)
        self.check_framed("sourceProgram")

    def test_boolean_peers_use_the_integer_type_and_its_arguments(self):
        source = """type Flag<I> = bool
type Label<I> = u8
record Pair<T> a b:T derive copy forget
fn id<T>(x:T):T => x
fn left<T>(a b:T):T => a
fn sum<T:integer>(a b:T):T => a +% b
fn flip(edit v:Flag<f32>):Label<f64>
  v = !v
  return 7
fn size<I:float>(tag:Label<I>):word => sizeof<I>()
pub fn caller(on:bool) -> before width after:word
  b:Flag<f32> := on
  n:Label<f64> := 7
  t := left(id(b), id(n))
  xs := [b,n]
  row := Pair(b, flip(edit b))
  k := sum(true, u8(255))
  return word(t) +% word(xs[0]) +% word(row.a), size(row.a), word(b) +% word(k)
"""
        fn = self.export(source, [c.c_bool])
        assert observe(fn, False) == (0, 8, 1)
        assert observe(fn, True) == (3, 8, 0)
        self.check_framed("sourceProgram")

        bad = self.work / "positive.vive"
        bad.write_text(source.replace("= u8", "= range<1,7,u8>"))
        self.assert_rejected([VIVE, "check", bad], "Convert the operands")

    def test_arithmetic_retains_the_first_matching_type_arguments(self):
        fn = self.export("""type Mark<T,I> = T
fn read<T,I>(v:&Mark<T,I>):&Mark<T,I>@v => &v
fn width<T,I>(v:Mark<T,I>, x:I):I => x
fn joined<T:float,I:float,J:float>(a:Mark<T,I>, b:Mark<T,J>):word
  value := width(a + b, 16777217.0)
  return value.bits
pub fn caller(n:word) -> first reversed wider:word
  a:Mark<f32,f32> := f32(n)
  b:Mark<f32,f64> := 1.0
  byte:Mark<u8,f64> := 255
  count:Mark<word,f32> := n
  x := joined(a, b)
  y := joined(b, a)
  loan := read(byte +% count)
  z := width(loan, 16777217.0)
  return x, y, z.bits
""", [WORD])
        assert observe(fn, 2) == (0x4B800000, 0x4170000010000000, 0x4B800000)
        self.check_framed("sourceProgram")

    def test_a_borrowed_float_keeps_the_first_matching_argument(self):
        fn = self.export("""type Key<T,P> = T
type Mark<P> = Key<f32,P>
fn read<T,P>(v:&Key<T,P>):&Key<T,P>@v
  guard sizeof<P>() == 4
  return &v
fn id<T>(x:T):T => x
fn hold<T>(x:&T):&T@x => &x
fn last<F:float>(a b c:F):F => c
fn pick<P:float>(m:Mark<P>, x:P):P => x
pub fn caller(n:word) -> value first second:word
  a:Mark<f32> := 1.0
  b:Mark<f64> := f32(n)
  tag := last(id(1.0), id(a), hold(b))
  copied := id(if n != 0 then read(tag) else read(&b))
  result := pick(copied, 16777217.0)
  other := pick(last(id(1.0), id(b), hold(a)), 16777217.0)
  return tag.bits, result.bits, other.bits
""", [c.c_uint64])
        assert observe(fn, 77) == (0x429A0000, 0x4B800000, 0x4170000010000000)
        assert not fn(0, *(c.byref(WORD()) for _ in range(3)))
        self.check_framed("sourceProgram")

    def test_applied_input_uses_its_storage_after_a_peer_fixes_the_parameter(self):
        fn = self.export("""type Byte<K> = u8
type Count<K> = u16
fn id<T>(x:T):T => x
fn read<K>(k:K, v:&Byte<K>):&Byte<K>@v => &v
fn bit(v:&word):&word@v => &v
fn save<K>(k:K, v:Count<K>):Count<K> => v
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

    def test_computed_arguments_precede_later_spellings_of_the_same_storage(self):
        fn = self.export("""type Tag<I> = word
record Row<X,T> value:X tag:T derive copy forget
type Label<I,X> = Row<Tag<X>,Tag<I>>
type Key<X,I> = Label<I,X>
type Echo<A> = A
record Pair<X,I> a b:Key<X,I> n:I derive copy forget
variant Maybe<T> = Empty | Some item:T derive copy forget
record Box<T> v:T derive copy forget
fn id<T>(x:T):T => x
fn inside<T>(b:Box<T>):T => b.v
fn loan<T>(x:&T):&T@x => &x
fn with_view<T>(item:T, peer:&T):T => item
fn keep<T>(a:T, b:Echo<T>):T => a
fn width<X:integer>(x:Tag<X>, n:X):word => sizeof<X>()
fn measure<X,I>(a b:Key<X,I>, n:X, m:I):word => sizeof<X>() *% 16 +% sizeof<I>()
fn size<A,B>(r:Row<A,B>, n:B):word => sizeof<B>()
fn extent<I,B>(r:Row<Tag<I>,B>, n:I):word => sizeof<I>()
fn relay<T>(item:Row<u32,T>):T => item.tag
fn step<X,I:integer>(a b:Key<X,I>, n:I):word => word(n +% 1)
fn finish<I:integer>(a b:Maybe<Tag<I>>, n:I):word
  branch := a
  match branch
    Empty => return word(n +% 1)
    Some(v) => return word(n +% 1) +% v
pub fn caller(c:word) -> value stored optional:word
  x:Tag<u8> := 1
  y:Tag<u16> := 2
  guard width(with_view(id(x), y), 255) == 1
  guard width(with_view(if c == 0 then y else x, x), 255) == 2
  a:Key<u32,u8> := Row(0, x)
  if c >= 3
    pair := if c == 3 then .(0,y) else Label(x,0)
    both := measure(keep(.(0,y),Row(x,0)),a,255,255)
    from_view := with_view(Key(x,0),loan(a))
    selected := measure(pair,from_view,255,255)
    return both selected pair.tag
  if c == 2
    whole := keep<Row<u8,word>>(inside(Box(Row(u8(3),0))), .(0,u16(5)))
    anchor:Row<Tag<u16>,word> := Row(y,7)
    retained := extent(keep(Box(Row(x,0)).v,anchor),255)
    wrapped := step([Row(x,0),Label(0,y)][0],a,65535)
    storage := size(whole,255)
    return storage retained wrapped
  b:Key<u32,u16> := Row(0, y)
  earlier := keep(Row(value:0, tag:x), id(b))
  rows := [id(earlier), b]
  n := if c == 0 then step(id(rows[0]), b, 255) else step(id(a), b, u16(255))
  first := if c == 0 then Box(0) else Box(x)
  p := Pair(id(.(value:0, tag:first.v)), b, 255)
  fresh := keep(Row(255,u16(2)), .(u8(5),0))
  fixed := size([.(0,u8(1)), fresh][0], 255)
  held := word(p.n +% 1) +% width(earlier.value, 255) +% word(fresh.value +% 1) +% fixed
  last:Maybe<Tag<u16>> := Maybe.Some(y)
  choice := finish(relay(.(0, if c == 0 then .Some(x) else id(Maybe.Empty()))), last, 255)
  return n held choice
""", [WORD])
        assert observe(fn, 0) == (0, 6, 1)
        assert observe(fn, 1) == (256, 6, 0)
        assert observe(fn, 2) == (8, 1, 0)
        assert observe(fn, 3) == (18, 18, 2)
        assert observe(fn, 4) == (18, 18, 0)
        self.check_framed("sourceProgram", "selectedExecution")

    def test_a_local_byte_format_preserves_applied_types(self):
        fn = self.export("""packed P value:u16le
type Tag<I,F> = word
fn id<T>(x:T):T => x
fn shared<T>(x y:T):T => x
fn next<I:integer>(tag:Tag<I,bytes<P>>, n:I):word => word(n +% 1)
pub fn caller(n:word) -> inline array_ sliced:word
  left:Tag<u8,bytes<P>> := n
  right:Tag<u16,bytes<P>> := n
  static if Tag<u8,bytes<P>>.bit_width != 64
    refuse
  row := [left]
  cut := row[..]
  return next(shared(id(left), right), 255), next(row[0], 255), next(cut[0], 255)
""", [WORD])
        assert observe(fn, 17) == (0, 0, 0)
        self.check_framed("sourceProgram")

        self.source.write_text("""type Tag<I,F> = word
pub fn caller():word => Tag<u8,bytes<Missing>>.max.bits
""")
        self.assert_rejected([VIVE, "check", self.source], "Missing")

    def test_specialization_preserves_format_and_prefix_names(self):
        fn = self.export("""type Tag<I,F> = u8
fn mark<prefix>(x:prefix):Tag<prefix,array<array<u8,1>,prefix>> => u8(0)
fn next<I:integer>(t:Tag<I,array<array<u8,1>,prefix>>, x:I):word => word(x +% 1)
fn lend<u16le>(x:u16le,data:bytes<u16le>) -> part:bytes<u16le>@data => data[..]
pub fn caller(n:u8) -> first second wrapped:word
  data:bytes := "ab"
  a := lend(n,data.u16le)
  b := lend<u8>(n,data.u16le)
  return a[0], b[0], next(mark(n),255)
""", [c.c_uint8])
        assert observe(fn, 3) == (0x6261, 0x6261, 0)
        self.check_framed("sourceProgram", "selectedExecution")

    def test_folded_member_checks_the_arguments_of_an_opaque_type(self):
        (self.work / "keys.vive").write_text("pub opaque record Key<T> item:T derive copy forget\n")
        source = """import keys (Key)
type Tag<K> = u8
pub fn caller():word => Tag<Key<u8>>.max.bits
"""
        fn = self.export(source, [], outputs=1)
        assert observe(fn) == (255,)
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

    def test_aggregate_peers_retain_independent_type_arguments(self):
        source = """type Flag<I> = bool
type Key<P,T> = T
type Check<P> = Key<P,bool>
record Pair<A,B> a:A b:B derive copy forget
type Row<P,Q,T> = Pair<Key<P,T>,Key<Q,T>>
record Box<P,Q,T> row:Row<P,Q,T> derive copy forget
fn read<P,T>(v:&Key<P,T>):&Key<P,T>@v => &v
fn first<P,Q,T>(box:Box<P,Q,T>):T => box.row.a
fn follow<T>(a b:Pair<T,T>):T => a.a
fn extent<T,P>(a:T, b:Key<P,T>, n:P):word => sizeof<P>()
fn high<P,Q,T>(row:Row<P,Q,T>, x:Q):Q => x
fn pick<I:float>(tag:Flag<I>, x:I):I => if tag then x else -x
pub fn caller(n:word) -> stored inline typed:word
  named:Key<u16,Pair<bool,bool>> := Pair(true,false)
  guard extent(Pair(false,true), named, 255) == 2
  key:Check<f64> := n != 0
  a := read(key)
  b:Key<f32,Flag<f32>> := true
  tag := first(Box(Pair(a,b)))
  value := follow(Pair(n != 0, true), Pair(tag,tag))
  x := pick(value, 16777217.0)
  y := high(Pair(a,b), 16777217.0)
  z := high(Pair(a,b), f64(16777217.0))
  return x.bits, y.bits, z.bits
"""
        fn = self.export(source, [c.c_uint64])
        for n, bits in [(0, 0xCB800000), (1, 0x4B800000)]:
            assert observe(fn, n) == (bits, 0x4B800000, 0x4170000010000000)
        self.check_framed("sourceProgram")

    def test_scalar_arguments_can_come_from_different_inputs(self):
        fn = self.export("""type Flag<I> = bool
type Key<P,T> = T
record Box<P,T> a:Key<P,T> b:T derive copy forget
fn id<T>(x:T):T => x
fn left<T,P>(a:T, b:Key<P,T>):T => a
fn right<T,P>(a:Key<P,T>, b:T):T => b
fn flag<I:float>(tag:Flag<I>, x:I):I => if tag then x else -x
pub fn caller(n:word) -> first stored projected:word
  raw:Key<f64,bool> := false
  other:Key<f64,Flag<f64>> := true
  narrow:Flag<f32> := n != 0
  held := right(raw, id(narrow))
  a := flag(left(id(narrow), other), 16777217.0)
  b := flag(held, 16777217.0)
  c := flag(Box(raw, narrow).b, 16777217.0)
  return a.bits, b.bits, c.bits
""", [c.c_uint64])
        for n, bits in [(0, 0xCB800000), (1, 0x4B800000)]:
            assert observe(fn, n) == (bits,) * 3
        self.check_framed("sourceProgram")

    def test_computed_field_supplies_stored_and_erased_arguments(self):
        value = "key"
        for _ in range(12):
            value = f"[Box({value})][0].value"
        fn = self.export(f"""type Key<P,T> = T
record Box<P,T> value:Key<P,T> derive copy forget
fn pick<P:float>(tag:Key<P,word>, x:P):P => x
pub fn caller(n:word) -> wrapped bits original:word
  key:Key<f32,word> := n
  tag := if n != 0 then {value} else key
  f := pick(tag, 16777217.0)
  return word(tag +% 1), f.bits, tag
""", [c.c_uint64])
        assert observe(fn, 0) == (1, 0x4B800000, 0)
        assert observe(fn, (1 << 64) - 1) == (0, 0x4B800000, (1 << 64) - 1)
        self.check_framed("sourceProgram")

    def test_identical_open_records_take_an_enclosing_peers_width(self):
        fn = self.export("""type Stamp<I> = u8
record Box<T> item:T derive copy forget
fn step<T:integer>(x y:T):T => x +% y
fn keep<T>(x y:T):T => x
fn marker<I>(x:Box<Stamp<I>>,v:I):word => sizeof<I>()
pub fn caller() -> wide narrow marked:word
  seed:Stamp<u16> := 1
  a := keep(Box(step(255,1)),Box(0))
  b := keep(keep(Box(step(255,1)),Box(0)),.(seed))
  return a.item, word(b.item), marker(b,0)
""", [])
        assert observe(fn) == (256, 0, 2)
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

    def test_nested_result_uses_the_workers_spelling_after_promotion(self):
        fn = self.export("""type Mark<F> = bool
type Key<T> = word
record Row<T> key:Key<T> data:T derive copy forget
fn id<T>(x:T):T => x
fn carry<T>(key:Key<T>, x:T):T => x
fn pick<F:float>(tag:Mark<F>, y:F):F => y
fn sum<F:float>(a b:F):F => a + b
fn step<T:integer>(key:Key<T>, a b:T):T => a +% b
fn plus<I:integer>(a b:I):I => a +% b
pub fn caller(n:u8) -> forwarded projected wide:word
  marked:Key<Mark<f32>> := 0
  narrow:Key<u8> := 0
  flag := n != 0
  tag:Mark<f32> := flag
  a := sum(1.0, pick(carry(marked, flag), 16777216.0))
  b := sum(1.0, pick(Row(narrow, id([flag, tag])[0]).data, 16777216.0))
  c := plus(step(narrow, n, u16(1)), 1)
  return a.bits, b.bits, c
""", [c.c_uint8])
        for n in (0, 255):
            assert observe(fn, n) == (0x4B800000, 0x4B800000, n + 2)
        self.check_framed("sourceProgram")

    def test_nested_aliases_keep_the_closest_matching_application(self):
        fn = self.export("""type Mark<P> = u8
type Tag<P,Q> = Mark<P>
type Flip<Q,P> = Tag<P,Q>
type Byte = Flip<u8,u16>
type Other<P,Q> = u8
type Row = Byte[1]
record Box<T> item:T derive copy forget
record Inner<I> box:Box<I> derive copy forget
type Line<P,Q> = Box<Tag<P,Q>[1]>
fn step<P:integer,Q:integer>(x:Tag<P,Q>, a:P, b:Q):word
  return word(a +% 1) +% word(b +% 1) +% x
fn nested<P:integer,Q:integer>(r:Box<Line<P,Q>>, a:P, b:Q):word
  return step(r.item.item[0], a, b)
fn at<P:integer,Q:integer>(xs:Tag<P,Q>[], a:P, b:Q):word => step(xs[0], a, b)
pub fn caller(n:u8) -> items boxed other:word
  xs:Row := [n]
  row := Inner(Box(xs))
  deep := Box(row.box)
  different:Other<u16,u8> := n
  return at(xs[..], 65535, 255), nested(deep, 65535, 255), step(different, 65535, 255)
""", [c.c_uint8])
        for n in (7, 255):
            assert observe(fn, n) == (n, n, 65536 + 256 + n)
        self.check_framed("sourceProgram")

    def test_field_storage_precedes_matching_arguments_and_literals(self):
        fn = self.export("""type Tag<I> = bool
record Cell<I> tag other:Tag<I> derive copy forget
record Box<T> item:T derive copy forget
type Boxed<I> = Box<Tag<I>>
record Row<I> box:Box<Tag<I>> value:I derive copy forget
fn id<T>(x:T):T => x
fn step<I:integer>(x:Tag<I>, y:I):I => if x then y +% 1 else y
pub fn caller(flag:bool, n:u16) -> marked narrow wide:word
  tag:Tag<u8> := flag
  other:Tag<u16> := false
  x := &tag
  cell := Cell(id(x), other)
  box:Boxed<u8> := Box(tag)
  row := Row(id(box), 255)
  next := Row(box, n)
  return step(cell.tag, 255), row.value +% 1, next.value +% 1
""", [c.c_bool, c.c_uint16])
        assert observe(fn, True, 255) == (0, 0, 256)
        assert observe(fn, False, 65535) == (255, 0, 0)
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
        fn = self.export("""type Tag<A> = word
type Same<I> = I
type Label<A,I> = I
record Box<T> value:T derive copy forget
fn keep<T>(x y:T):T => x
fn id<T>(x:T):T => x
fn next<I:integer>(n:I, tag:&Same<I>):I => n +% 1
fn step<I:integer>(box:Box<I>, n:Same<I>):I => n +% 1
fn delta<I:integer,A>(n:Label<A,I>, k:&I):word => word(n +% 1) +% sizeof<A>()
fn extent<A>(k:Tag<A>, n:A):word => sizeof<A>()
pub fn caller() -> nested cell item fresh mark:word
  k:Tag<u8> := 1
  n := u16(65535)
  a:Label<u8,u16> := n
  guard delta(id(a), k) == 65537
  box:Box<word> := Box(1)
  x := keep(next(u16(65535), k), 0)
  y := [next(n, id(k)), u16(1)]
  z := step(id(box), n)
  return x, y[0], z, step(Box(u8(1)), u16(255)), extent(y[0], 0)
""", [], outputs=5)
        assert observe(fn) == (65536, 65536, 65536, 256, 1)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_implicit_borrow_keeps_the_application_inside_a_loan_alias(self):
        fn = self.export("""type Mark<I,V> = V
type Loan<I,V> = &Mark<I,V>
fn extent<I,V>(tag:Loan<I,V>, n:I):word => sizeof<I>()
pub fn caller() -> scalar row fixed:word
  k:Mark<u8,word> := 1
  pair:Mark<u8,word[2]> := [1,2]
  guard extent(k, 0) == extent(&k, 0)
  return extent(k, 0), extent(pair, 0), extent(pair, u16(0))
""", [])
        assert observe(fn) == (1, 1, 2)
        self.check_framed("sourceProgram")

    def test_float_intrinsics_keep_the_first_application_at_their_precision(self):
        fn = self.export("""type Tag<I> = f32
fn extent<I>(x:Tag<I>):word => sizeof<I>()
pub fn caller(bits:word) -> root first second square fused:word
  x:Tag<u8> := f32.from_bits(bits)
  y:Tag<u16> := 4
  z:f32 := 2
  r := sqrt(x)
  f := fma(z,y,x)
  return extent(sqrt(x)), extent(fma(z,x,y)), extent(f), r.bits, f.bits
""", [WORD], outputs=5)
        assert observe(fn, 0x41100000) == (1, 1, 2, 0x40400000, 0x41880000)
        assert observe(fn, 0x80000000) == (1, 1, 2, 0x80000000, 0x41000000)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_numeric_conversions_supply_the_selected_type_arguments(self):
        fn = self.export("""type Mark<I,V> = V
type Key = Mark<u8,word>
type Sample<F> = Mark<u8,F>
fn extent<I,V>(key:Mark<I,V>, n:I):word => sizeof<I>()
fn step<I:integer,F:float>(x:&Mark<I,F>, n:I):I => n +% 1
fn wrap<F:float>(x:F):word
  row := [step(Sample<F>(x), 255), u16(1)]
  return row[0]
pub fn caller(bits:word) -> size wrapped raw:word
  key := Key(bits)
  sample := Sample<f32>(f32.from_bits(bits))
  return extent(key, 0), wrap(sample), sample.bits
""", [WORD])
        for bits in (0x80000000, 0x7fa12345):
            assert observe(fn, bits) == (1, 0, bits)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_resident_reads_keep_the_element_arguments(self):
        fn = self.export("""type Tag<I> = word
type Rows<I> = buffer<Tag<I>>
type Ticket<I> = destination<Tag<I>>
fn fill<I>(out:&destinations<word>, take dst:Ticket<I>@out, n:I)
  tag := sizeof<I>()
  slots.fill(out, dst, tag)
fn bump<I:integer>(x:Tag<I>, n:I):I => if x == 1 then n +% 1 else n
fn peek<I:integer>(x:&Tag<I>, n:I):I => bump(x, n)
fn cut(edit rows:mutslice<Tag<u8>>):word
  row := rows[..][0]
  guard peek(&rows[0,1][0], 255) == 0
  return bump(row, 255)
pub fn caller() -> loan value taken:word
  x:Tag<u8> := 1
  rows:Rows<u8> := buffer.init<Tag<u8>>(1)
  using on fail rows
    buffer.put(rows, x)?
    guard cut(edit rows[..]) == 0
  compact.open(cur, rows)
  using cur
  compact.keep(cur, compact.next(cur))?
  a := [peek(compact.last(cur), 255), u16(1)]
  n := bump(compact.last(cur), 255)
  let pool:destinations<Tag<u8>>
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
        fn = self.export("""type Tag<I> = word
fn bump<I:integer>(x:Tag<I>, n:I):I => if x == 7 then n +% 1 else n
fn write<I:integer>(edit x:Tag<I>, n:I):I
  x = 3
  return n +% 1
pub fn caller() -> copied cut edited:word
  xs:Tag<u8>[2] := [3,7]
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

    def test_static_integer_peers_keep_the_first_applied_type(self):
        fn = self.export("""type Tag<I> = u8
type Plain = u8
type Half = Tag<u16>
fn extent<I>(x:Tag<I>, n:I):word => sizeof<I>()
pub fn caller() -> direct frozen branch first value:word
  static sum := Plain(250) +% Half(7)
  static selected := if true then Plain(2) else Half(4)
  static prior := Tag<u8>(1) +% Half(2)
  n := extent(Plain(250) +% Half(7), 0)
  return n, extent(sum,0), extent(selected,0), extent(prior,0), sum
""", [], outputs=5)
        assert observe(fn) == (2, 2, 2, 1, 1)
        self.check_framed("sourceProgram", "sourceEvaluation")

    def test_borrowed_computed_input_fixes_the_result_before_promotion(self):
        fn = self.export("""type Tag<I> = word
fn id<T>(x:T):T => x
fn keep<T>(a b:T):T => a
fn narrow<I:integer>(tag:&Tag<I>, n:I):I => if tag == 0 then n else n +% 1
pub fn caller(p:bool) -> item arm fixed:word
  x:Tag<u8> := 1
  y:Tag<u16> := 0
  vals := [narrow(id(x), 255), u16(7)]
  chosen := keep(narrow(if p then x else y, 255), u16(1))
  wide := narrow(id(x), u16(255))
  return vals[0], chosen, wide
""", [c.c_bool])
        assert observe(fn, True) == (0, 0, 256)
        assert observe(fn, False) == (0, 255, 256)
        self.check_framed("sourceProgram")

    def test_aggregate_arguments_fix_the_width_before_a_wider_destination(self):
        fn = self.export("""type Mark<I> = u8
type Items<I> = Mark<I>[2]
type Range<I> = Mark<I>[]
record Box<T> item:T derive copy forget
type Row<I> = Box<Mark<I>>
fn at<I:integer>(xs:Range<I>, y:I):I => I(xs[0]) +% y
fn step<I:integer>(x:Box<Mark<I>>):I => I(x.item) +% 1
fn replace<I:integer>(edit xs:mutview<Mark<I>>, y:I):I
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
        fn = self.export("""type Tag<I> = bool
record Box<T> value:T derive copy forget
type Row<I> = Box<Tag<I>>
type Rows<I> = Row<I>[1]
fn id<T>(x:T):T => x
fn next<I:integer>(tag:Tag<I>, n:I):I => if tag then n +% 1 else n
pub fn caller(flag:bool) -> direct nested projected:word
  tag:Tag<u8> := flag
  pair := [true, id(tag)]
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
