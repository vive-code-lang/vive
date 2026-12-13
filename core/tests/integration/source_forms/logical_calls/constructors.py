"""Product construction, field updates and cleanup on refusal."""
import ctypes as c
import unittest

from caller import BYTE, Caller, VIVE, WORD, observe


class Constructors(Caller):
    def test_constructor_ranges(self):
        source = """struct Sample<T>
  tag:word
  low high:T
  scale:u8

fn caller(low high:word) -> a b c:word
  let row:Sample<word> = Sample(17, .., 2)
  let base:Sample<word> = Sample(..3)
  return row.low, row.high, row.tag + word(row.scale) * word(base.scale) + base.high
"""
        fn = self.export(source, [WORD, WORD])
        assert observe(fn, 41, 73) == (41, 73, 26)
        # The repeated literal must fit the last field even when it fits the others.
        bad = self.work / "bad.vive"
        bad.write_text(source.replace("..3", "..256"))
        self.assert_rejected([VIVE, "check", bad], "outside u8")

        # A C layout alone does not grant permission to copy a nested field.
        bad.write_text("record Key repr C id:word\nstruct Pair first last:Key\n")
        self.assert_rejected([VIVE, "check", bad], "cannot derive")

    def test_imported_field_defaults(self):
        (self.work / "bounds.vive").write_text("""places: u16
signature: start first:u8
struct Bounds start stop
struct Sample
  tag:u8 first last
  count:u32
""")
        fn = self.export("""imports bounds
places: word
fn caller(value) -> a b c
  pair := Bounds(value, 7)?
  row := Sample(9, pair.start, pair.stop, count: 65536)
  return word(row.first) + word(row.count), sizeof<Bounds>(), sizeof<Sample>()
""", [WORD])
        assert observe(fn, 511) == (66047, 4, 12)
        self.check_framed()

    def test_defaults_after_input_groups(self):
        fn = self.export("""places: word
arithmetic wrapping
signature X x
signature Y y
struct Triple x y:word fee:word=3
private fn score(..one:X, ..two:Y, fee=5, scale=1) => one.x + two.y + fee * scale
fn caller ..left:X ..right:Y fee -> a b c
  if fee
    row := Triple(..left, ..right)
    return row.fee, score(..left, ..right)?, score(..left, ..right, y: 11)?
  picked := Triple(..left, ..right, fee: 7)
  first := score(..left, ..right, 6, scale: 2)?
  last := score(..left, ..right, two.y: 11, scale: picked.fee)?
  return picked.fee, first, last
""", [WORD, WORD, WORD])
        assert observe(fn, 4, 5, 100) == (3, 14, 20)
        assert observe(fn, 4, 5, 0) == (7, 21, 50)
        self.check_framed()

    def test_field_initializers(self):
        (self.work / "width.vive").write_text("private record Width open in caller.vive x y:u8=7 derive copy forget\n")
        fn = self.export("""imports width
places: word
arithmetic wrapping
type Narrow<T> = i8
struct Packet<T>
  delta:Narrow<T> = -0x2_f
  count:T
  x y = 0x10
type Item = Packet<word>
fn caller count -> a b c
  let w:Width = .()
  x = count
  p := Item(count: count)
  q := Item(2, count)
  r := Item(..q x: 8)
  f := Item(..)
  z := Item(..0)
  return (p.delta.bits & 255) + p.count + word(w.x), p.x + q.y + r.x + r.delta.bits, f.x + f.y + z.y
""", [WORD])
        assert observe(fn, 3) == (219, 42, 19)
        self.check_framed()

        bad = self.work / "bad.vive"
        for field, body, reason in [
            ("word", "row := Pair(x: x)", "missing required record field 'fee'"),
            ("word=3", "row := Pair(1)", "missing required record field 'x'"),
            ("word=3", "row := Pair(fee: 1)", "missing required record field 'x'"),
            ("word=3", "fee := x\n  take_fee := move fee\n  row := Pair(..)", "not definitely live"),
            ("word=3", "fee := Box(x)\n  row := Pair(..)", "expected word, found Box"),
            ("word=3", "p := Box(x)\n  row := Pair(..p)", "has no field 'fee'"),
            ("u8=256", "row := Pair(1, 2)", "integer field in range"),
            ("f32=0", "row := Pair(1, 2)", "integer field in range"),
        ]:
            bad.write_text(f"places: word\nstruct Box x\nstruct Pair fee:{field} x\nfn caller x =>\n  {body}\n  return row.x\n")
            self.assert_rejected([VIVE, "check", bad], reason)

    def test_contextual_constructor(self):
        source = """struct Pair high low:word
struct Box<T> pair:T tag:u8
private fn make(high low:word) -> box:Box<Pair> = .(.(..), 7)
private fn score(box:Box<Pair>) -> value:word = 10 * box.pair.high + box.pair.low
fn caller(high low:word) -> a b c:word
  box := make(..)?
  box.pair = .(low, high)
  return score(.(.(..), 3))?, box.pair.high, word(box.tag)
"""
        fn = self.export(source, [WORD, WORD])
        assert observe(fn, 9, 4) == (94, 4, 7)
        self.check_framed()

        bad = self.work / "bad.vive"
        bad.write_text(source.replace("box := make(..)?", "box := .(.(..), 7)"))
        self.assert_rejected([VIVE, "check", bad], "needs an expected record type")

    def test_qualified_variant(self):
        source = """variant Maybe<T> = Empty | Some value:T derive copy forget
variant Count = Some n:word | Empty derive copy forget
type Tiny = Maybe<u8>

fn caller(n:word) -> value a b:word
  big := Maybe.Some(n)
  other := Count.Some(n)
  vacant := Maybe.Empty<u8>()
  on fail return big.tag, other.tag, vacant.tag
  tiny:Tiny := Maybe.Some(n)?
  match tiny
    Empty => fail
    Some(x) => return word(x), big.tag, other.tag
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

        # The alias preserves the loan. Maybe.Empty still calls the receiver.
        fn = self.export("""variant Maybe<T> = Empty | Some value:T derive copy forget
struct Receiver base:word
sealed variant Held anchored Receiver = Present field:ref<word>
type View<T> = Held
private fn hold(p:&Receiver) -> item:View<word>@p
  if p.base return View.Present(&p.base)
  return Held.Present(&p.base)
private fn Empty(self:&Receiver) -> n:word
  return self.base
fn caller(n:word) -> x y z:word
  Maybe := Receiver(n)
  item := hold(&Maybe)?
  match item
    Present(..) =>
      ref.word(y, field)
      return Maybe.Empty()? +% 3, y, 0
""", [WORD])
        assert observe(fn, 4) == (7, 4, 0)
        assert observe(fn, 0) == (3, 0, 0)
        self.check_framed()

    def test_imported_case_errors(self):
        (self.work / "model.vive").write_text("module model;\npub variant Item<T> { Empty, Value(v:T) }\n")
        for binding, reason in [
            ("item := db.Item.Missing()", "unknown db.Item alternative 'Missing'"),
            ("item := db.Item.Empty()", "cannot infer 'T' for 'db.Item'"),
            ("item := db.Item.Value(1, 2)", "'db.Item.Value' expects 1 field"),
            ("item:db.Item<word> := Value(1, 2)", "'Value' expects 1 field"),
        ]:
            self.source.write_text(f"import model as db\nfn caller():word\n  {binding}\n  return item.tag\n")
            self.assert_rejected([VIVE, "check", self.source], reason)

    def test_inferred_record(self):
        source = """struct Pair<T> left right:T
type Row<U> = Pair<U>
struct Wrap<T> pair:Pair<T>
private fn next(edit seen:word, digit stop:word) -> value:u16
  seen = seen * 10 + digit
  guard digit != stop
  return u16(digit)
fn caller(stop:word) -> seen a b:word
  seen = 0
  miss:Row<u16> := Pair(55 66)
  on fail return seen, miss.left, miss.right
  row := Row(next(edit seen, 1, stop)?, next(edit seen, 2, stop)?)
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
            ("Pair(7,", "Pair(stop,", "matches both 'word' and 'u16'"),
            ("Wrap<T>", "Wrap<T,K>", "cannot infer 'K'"),
        ]:
            bad.write_text(source.replace(old, new))
            self.assert_rejected([VIVE, "check", bad], reason)

    def test_computed_field_context(self):
        source = """struct Pair<T> left right:T
private fn next(edit seen:word, n:word) -> item:u16
  seen++
  return u16(n)?
fn caller(n:word) -> seen total fraction:word
  seen = 0
  on fail return seen 11 12
  p := Pair(7, next(edit seen, n)?)
  row := [next(edit seen, n + 1)?, 1]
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
        bad.write_text(source.replace("Pair(7,", "Pair(u8(7),"))
        self.assert_rejected([VIVE, "check", bad], "matches both 'u8' and 'u16'")

    def test_static_elements(self):
        fn = self.export("""places: word
private fn step edit seen, index stop -> x
  seen = seen * 10 + index
  guard index != stop
  return index
private fn decimal x y z => x*100 + y*10 + z
private fn digits a:word[3] n -> count order
  return n, decimal(static for i in ..3 => a[i])?
fn caller stop -> seen count order
  seen = 0
  on fail return seen 88 99
  static expand i, n in [2 3 1]
    v{i} = n
  static for {i} in [3]
    count, order = digits([static for {i} in 0..{i} => step(edit seen, v{i}, stop)?], {i})?
""", [WORD])
        assert observe(fn, 0) == (231, 3, 231)
        assert observe(fn, 3) == (23, 88, 99)
        self.check_framed()

    def test_array_constructor(self):
        source = """places: word
type Pair<T> = T[2]
struct Sample values:Pair<u16>
private next edit visits, x =>
  visits += 1
  x
private replace edit out:Sample edit visits, first second
  out.values = [next(edit visits, first)?, next(edit visits, second)?]?
private fn initial() -> values:Pair<u16>
  return [7 9]
fn caller(first second) -> seen left right
  let out:Sample = .(initial()?)
  visits = 0
  replace out visits first second else done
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
        source = """fn caller(i:word) -> x y n:word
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
        for values, reason in [("[i value]", "declare an array type"), ("[]", "at least one element")]:
            bad.write_text(source.replace("[4 value]", values))
            self.assert_rejected([VIVE, "check", bad], reason)

    def test_owned_array(self):
        (self.work / "bins.vive").write_text("""places: word
private mobile record Bin read items:buffer<word> read total:word derive zero(total:7)
record Wrap<T> bin:T derive copy forget
type Row = Wrap<Bin>
fn add(edit entry:Row, value:word)
  place row = entry.bin
  buffer.reserve row.items 1 ?
  fresh := value
  buffer.put row.items fresh ?
  row.total += value
  guard value & 1
""")
        fn = self.export("""imports bins
type Trio<T> = T[3]
fn caller(index value probe:word) -> ok total count:word
  using rows:Trio<Row> = ..0
  accepted = 0
  if try add(edit rows[index], value)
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
struct Header<T> route:Route wrapped:i16 offset:u8 count:T
struct Next value:u8
private fn Next(edit log:mutbytes, count:i32) -> value:i32
  log[0] += 1
  return count

fn caller(edit log:mutbytes, route take_count, base:i8, count:i32) -> a b c
  let row:Header<u16> = Header(.., base +% 1, 255 +% 1, if take_count then Next(edit log, count)? else u16(7))?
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
struct Row first:word last:u8
private fn tick(edit row:Row, value) -> count
  row.first += 1
  return value
private fn replace(edit row:Row, value)
  row = .(row.first, tick(edit row, value)?)?
fn caller(value) -> first last accepted
  row := Row(7, 9)
  if try invoke replace(row, value)
    return row.first, word(row.last), 1
  return row.first, word(row.last), 0
""", [WORD])
        assert observe(fn, 255) == (7, 255, 1)
        assert observe(fn, 256) == (8, 9, 0)
        self.check_framed()

    def test_variant_payload(self):
        fn = self.export("""variant Token = End | Letter byte:u8 rest:word derive copy forget
private fn next(edit n:word): word
  before := n
  n++
  return before
private fn read(edit n:word): Token
  return Letter(next(edit n)?, next(edit n)?)?
fn caller(val n:word) -> at value rest:word
  if !try read(edit n, token) return n 0 0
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
  item := Letter(n)?
  return n
""")
        self.assert_rejected([VIVE, "check", bad], "unknown procedure 'Letter'", "annotate the destination")

    def test_checked_constructor_move(self):
        fn = self.export("""places: word
record Packet input fresh:owner code:u8
private fn fresh(x) -> item:owner
  owner.from item x ?
private fn wrap(take input:owner, x) -> packet:Packet ! input
  return .(move input, fresh(x)?, x)?
fn caller(x) -> a b c
  let input:owner = fresh(9)?
  let packet:Packet
  if try invoke wrap(input, x, packet)
    let first second:owner
    let code:u8
    unpack packet first second code
    on fail drop(first, second)
    left, right = first[0], second[0]
    id = word(code)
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
arithmetic wrapping
private fn down(edit n)
  n--

arithmetic checked
struct Row value:u8
private fn advance(edit cursor) -> i
  old = cursor
  cursor++
  return old

fn caller(start:u8) -> value visits wrap
  let rows:Row[1] = ..0
  rows[0].value = start
  cursor = 0
  turn = 0
  down(edit turn)?
  on fail goto finish
  rows[advance(edit cursor)?].value++
  cursor++
  finish:
  return word(rows[0].value), cursor, turn
""", [c.c_uint8])
        assert observe(fn, 254) == (255, 2, (1 << 64) - 1)
        assert observe(fn, 255) == (255, 1, (1 << 64) - 1)
        self.check_framed()

    def test_checked_update(self):
        fn = self.export("""places: word
struct Entry value:u8 next last:u16
private fn advance(edit cursor) -> index
  old = cursor
  cursor += 1
  return old

fn caller(value, last:i32) -> a b c
  let rows:array<Entry,2> = ..0
  let seed:Entry = ..0
  initial = 9
  set seed(last: initial)?
  rows[0] = seed
  cursor = 0
  on fail goto finish
  set rows[advance(edit cursor)?](value, next: rows[0].value +% 1, last)?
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
private fn at(edit calls, i) -> pos
  calls += 1
  return i
fn caller i j -> calls same changed
  calls = 0
  on fail return calls 9 9
  let rows:Cell[2] = .(Cell(0), Cell(0))
  same = rows[at(edit calls, i)?] == rows[at(edit calls, j)?]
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
