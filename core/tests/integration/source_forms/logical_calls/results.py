"""Result placement, tuple publication and both call exits."""
import ctypes as c
import unittest

from caller import BYTE, Caller, HERE, NATIVE, VIVE, WORD, observe


class Results(Caller):
    def test_match_contextual_names(self):
        fn = self.export("""fn try(n:word):word => n
fn parallel(n:word):word => n
pub fn caller(n:word):word
  match try(n)
    0 => return 11
  match parallel(n)
    1 => return 22
    _ => return 33
""", [WORD])
        assert [observe(fn, n)[0] for n in range(3)] == [11, 22, 33]
        self.check_framed()

    def test_matched_refusal(self):
        source = """resource Job id:word

fn classify(take job:Job, reject:word) -> accepted:word ! reason:word, job
  if reject != 0
    reason = reject
    fail
  unpack job accepted

pub fn caller(reject:word):word
  let offer:Job
  n := 40
  pack offer n
  match try classify(move offer, reject)
    err(code, recovered) =>
      unpack recovered n
      return n +% code
    ok(id) => return id
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 0)[0] == 40
        assert observe(fn, 2)[0] == 42
        self.check_framed()
        for old, new, reason in [
            ("ok(id) => return id", "", "missing exit arm"),
            ("ok(id) => return id", "ok(id) => return code", "code"),
            ("err(code, recovered)", "err(code)", "binding for each field"),
        ]:
            self.source.write_text(source.replace(old, new))
            self.assert_rejected([VIVE, "check", self.source], reason)

    def test_repeated_result(self):
        source = """places: word
arithmetic wrapping
struct Item value
private fn item value -> :Item = .(..)
private fn amount row:Item => row.value
private fn read_small i =>
  guard i < 3
  return i + 1

fn caller n -> sum accepted refused
  sum accepted refused = ..0
  for i in ..n
    if !try read_small(i, part)
      refused += 1
      part = 0
    else accepted += 1
    sum += amount(item(part))?
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 5) == (6, 3, 2)
        self.check_framed()
        src = self.work / "bad.vive"
        for bad, reason in [
            (source.replace("refused += 1", "refused += part"), "not definitely live"),
            (source.replace("  for i", "  part = 9\n  for i"), "must be vacant"),
        ]:
            src.write_text(bad)
            self.assert_rejected([NATIVE, "export", src, "caller", "vive_caller"], reason)

    def test_forwarded_results(self):
        fn = self.export("""places: word
private fn pair(val key) -> low high ! low
  low = key
  guard key < 8
  high = key +% 1
fn caller key -> hits low high
  hits low high = 0 91 92
  on fail return hits low high
  let keys:word[2] = .(key key)
  keys[0].pair(..)?
  hits +%= 1
  pair(high, ..)?
  hits +%= 1
  pair(high +% 1, ..)?
  hits +%= 1
""", [WORD])
        assert observe(fn, 1) == (3, 4, 5)
        assert observe(fn, 5) == (2, 8, 7)
        assert observe(fn, 7) == (1, 8, 8)
        assert observe(fn, 8) == (0, 8, 92)
        self.check_framed()

    def test_vacant_tuple_paths(self):
        fn = self.export("""places: word
struct Pair low high:word
private fn split k -> low high
  low high = k, k +% 1
private fn choose k -> low high
  if k & 1
    split(k, ..)?
    return
  split(0, ..)?
private fn advance(edit row:Pair)
  place ..row
  split(high, ..)?
private fn accumulate n =>
  sum = 0
  for i in ..n
    split(i, ..)?
    high++
    sum += low + high
  sum
fn caller seed -> first second third
  let low high
  k = seed +% 1
  choose(..)?
  row := Pair(low high)
  advance(edit row)?
  return accumulate(low)?, row.low, row.high
""", [WORD])
        assert observe(fn, 2) == (12, 4, 5)
        assert observe(fn, 3) == (0, 1, 2)
        self.check_framed()

    def test_result_selection(self):
        source = """places: word
struct Cell<T> low:T
type Selected<A,B> = B
struct Packet cell:Cell<u8>

private fn advance edit clock -> c:Cell<u8>
  clock += 1
  guard clock > 1
  return .(u8(clock))

private fn digits a b c -> total = 100 * a + 10 * b + c
private saved<T>(value:T) -> c:Selected<word,Cell<T>> = .(value)
private fn lend data:bytes -> part:bytes@data = data[..]
private fn borrow p:&Packet -> row:&Packet@p = &p
private fn octet c:&Cell<u8> -> value:u8 = c.low

private fn advance_row edit clock, data:bytes -> order byte successor
  n = digits(clock, advance(edit clock)?.low, clock)?
  while clock < data.len && advance(edit clock)?.low < data.len
    continue
  item = lend(data)?[clock & 1]
  p := Packet(Cell<u8>(u8(clock)))
  field := octet(&borrow(&p)?.cell)?
  next := 1 + saved(field)?.low
  return n, item, next

fn caller val clock, data:bytes -> order byte successor
  if try advance_row(..) return
  return clock, 0, 0
"""
        fn = self.export(source, [WORD, BYTE, c.c_size_t])
        self.check_framed()
        values = (c.c_uint8 * 2)(7, 8)
        assert observe(fn, 2, values, 2) == (233, 8, 4)
        longer = (c.c_uint8 * 6)(7, 8)
        assert observe(fn, 2, longer, 6) == (233, 7, 7)
        assert observe(fn, 0, values, 0) == (1, 0, 0)
        assert observe(fn, 2, values, 1) == (3, 0, 0)
        assert observe(fn, 254, values, 2) == (255, 0, 0)

    def test_call_assignment(self):
        fn = self.export("""places: word
struct Meter peak:word seen:word
private fn sample(edit m:Meter) -> :word
  m.peak += 1
  m.seen += 1
  return m.seen

private fn offer peak step limit -> :word
  guard step <= limit
  return peak + step

private fn apply(edit m:Meter, limit:word)
  m.peak .= offer(sample(edit m)?, limit)?

fn caller limit -> peak seen accepted
  m := Meter(7 2)
  accepted = 0
  if try apply(edit m, limit) then accepted = 1
  peak seen = m.peak m.seen
  peak .= max(limit)
  seen .= min(limit)
""", [WORD])
        assert observe(fn, 2) == (8, 2, 0)
        assert observe(fn, 3) == (10, 3, 1)
        assert observe(fn, 12) == (12, 3, 1)
        self.check_framed()

    def test_indexed_call_assignment(self):
        fn = self.export("""places: word
private fn next edit i -> :word
  before = i
  i += 1
  return before

private fn pair x y => x + y

fn caller initial -> sum other cursor
  let buckets:word[2] = ..0
  buckets[0] = 7
  buckets[1] = 9
  i = initial
  buckets[i16(next(edit i)?)] .= pair(next(edit i)?)?
  at = initial
  buckets[at] .= pair(next(edit at)? + 1)?
  sum other cursor = buckets[0] buckets[1] i
""", [WORD])
        assert observe(fn, 0) == (9, 9, 2)
        assert observe(fn, 1) == (7, 13, 3)
        self.check_framed()

    def test_terminal_word_operations(self):
        fn = self.export("""places: word
private fn packed a b =>
  lane.add(a,b,8)
private fn leading value =>
  clz(value)
fn caller a b -> sum zeros physical
  sum = packed(a,b)?
  zeros = leading(a)?
  lane.add(physical,a,b,8)
""", [WORD, WORD])
        assert observe(fn, 0x1FF, 1) == (0x100, 55, 0x100)

    def test_terminal_results(self):
        source = """places: word
struct Row first last
private fn row first last -> :Row
  .(..)
private fn last take read:Row =>
  using read
  read.last
private fn item data:bytes<u16le> pos -> sample ! sample
  sample = 99
  if !data.len fail
  sample = data[pos]
private fn load_item data:bytes<u16le> pos =>
  item(..)?
private fn lookup data:bytes<u16le> pos =>
  data.load_item(pos)?
private fn bounded value =>
  min(value, 2000)
private fn pair_of first last -> :Row
  Row(first, bounded(last)?)
fn caller data:bytes<u16le> pos -> a b c
  if !try lookup data pos value return ..0
  pair := row(pos value)?
  limited := pair_of(pos, last(move pair)?)?
  last(move limited)?, pos, 1
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD])
        self.check_framed()
        data = (c.c_uint8 * 5)(1, 2, 3, 4, 5)
        assert observe(fn, data, len(data), 1) == (1027, 1, 1)
        assert observe(fn, data, len(data), 2) == (0, 0, 0)
        assert observe(fn, data, 0, 0) == (0, 0, 0)
        data[3] = 255
        assert observe(fn, data, len(data), 1) == (2000, 1, 1)
        for ty in ("f32", "f64"):
            self.source.write_text(f"fn caller x y:{ty} -> :{ty}\n  (x + y)\n")
            self.check_framed()
        entry = "fn missing data:bytes<u16le> pos =>\n"
        for body in ("  item(data pos answer)?", "  invoke item data pos answer ?", "  if pos\n    data[pos]"):
            file = self.work / "bad.vive"
            file.write_text(source + entry + body + "\n")
            self.assert_rejected([VIVE, "check", file])

    def test_terminal_float_and_mask(self):
        fn = self.export("""places: word
codes Signal
  Idle Retry=6
end
private fn root x:f64 -> :f64
  sqrt(x)
private fn linear x y:f64 -> :f64
  fma(x,y,1.0)
private fn flags() =>
  maskof(Signal, Retry)
private fn scale() -> :f64
  static(sqrt(4))
fn caller n -> root_bits linear_bits mask
  x:f64 := f64(n)
  a:f64 := root(x)?
  b:f64 := linear(x,scale()?)?
  return a.bits, b.bits, flags()?
""", [WORD])
        # Binary64 encodings of 3 and 19, followed by the Retry mask.
        assert observe(fn, 9) == (0x4008000000000000, 0x4033000000000000, 64)
        self.check_framed()

    def test_ordered_value(self):
        source = (HERE / "ordered_value.vive").read_text()
        fn = self.export(source, [WORD, WORD])
        self.check_framed()
        assert observe(fn, 1, 99) == (33, 2, 1)
        assert observe(fn, 0, 7) == (22, 3, 1)
        assert observe(fn, 0, 0) == (11, 3, 1)
        assert observe(fn, 99, 7) == (0, 1, 0)
        assert observe(fn, 3, 7) == (0, 2, 0)
        invalid = self.work / "bad.vive"
        for body, location, message in [
            ("  => 7\n  5", "2:3", "expected a predicate"),
            ("  x =>\n  5", "2:5", "expected a selected value"),
            ("  x => 7", "2:5", "expected a final fallback value"),
            ("  for i in ..x\n    i == 3 =>\n  0", "3:12", "expected a selected value"),
        ]:
            invalid.write_text("fn bad(x:word) -> :word\n" + body + "\n")
            self.assert_rejected([VIVE, "check", invalid], f":{location}: S_SYNTAX: {message}")

    def test_ordered_assignment(self):
        source = (HERE / "ordered_assignment.vive").read_text()
        update = self.export(source, [WORD])
        self.check_framed()
        assert observe(update, 0) == (17, 3, 1)
        assert observe(update, 1) == (17, 5, 0)
        assert observe(update, 4) == (13, 3, 1)
        assert observe(update, 7) == (99, 5, 1)
        assert observe(update, 8) == (17, 7, 0)
        assert observe(update, 16) == (81, 3, 1)
        assert observe(update, 24) == (115, 7, 1)

    def test_indexed_assignment(self):
        index = self.export("""places: word
private fn store(edit cells:word[1], i, flag)
  cells[i] =
    static for n in [1 2]
      flag == n => 22 + n
  cells[i] |= (flag ==
               3) => 2
fn caller i flag -> cell accepted extra
  let cells:word[1] = ..0
  cells[0] = 5
  status = 0
  if try store(cells i flag)
    status = 1
  return cells[0], status, 9
""", [WORD, WORD])
        self.check_framed()
        assert observe(index, 1, 0) == (5, 1, 9)
        assert observe(index, 1, 1) == (5, 0, 9)
        assert observe(index, 0, 1) == (23, 1, 9)

        assert observe(index, 0, 2) == (24, 1, 9)
        assert observe(index, 0, 3) == (7, 1, 9)
        assert observe(index, 1, 3) == (5, 0, 9)

    def test_braced_positional_groups(self):
        fn = self.export("""frame module groups;
fn pair(n step:word) -> low high:word { return n, n +% step; }
fn caller(n:word) -> first other saved:word {
  a b := pair(n 3)?;
  a b = b a;
  return a b n;
}
""", [WORD])
        assert observe(fn, 8) == (11, 8, 8)
        self.check_framed()

    def test_braced_assignment(self):
        pair = self.export("""frame module writes;
fn caller(x:word) -> a:word, b:word, c:word {
  a, b = {
    x == 1 => 1, 2;
    _ => 9, 7;
  }
  c = a;
  c = x == 2 => b;
  c ^= { x == 2 => 1; x == 3 => 3; }
}
""", [WORD])
        self.check_framed()
        assert observe(pair, 0) == (9, 7, 9)
        assert observe(pair, 1) == (1, 2, 1)
        assert observe(pair, 2) == (9, 7, 6)
        assert observe(pair, 3) == (9, 7, 10)

        invalid = self.work / "bad.vive"
        for body, message in [
            ("    i => 7", "not definitely live"),
            ("    i =>", "expected a selected value"),
            ("    _ => 8\n    i => 7", "expected the fallback to be last"),
        ]:
            invalid.write_text(f"fn get(i:word) -> out:word\n  value =\n{body}\n  out = value\n")
            self.assert_rejected([VIVE, "check", invalid], message)

    def test_early_rules(self):
        fn = self.export("""places: word
fn caller n target -> position stop, kind=0
  let cap = fn(value:word) -> limit:word
    value > 8 => 8
    return value
  end = cap(n)?
  for i in ..end
    match i
      2 =>
        target == 77 => i end 9
      _ =>
        i == target => i end
  return end end 1
""", [WORD, WORD])
        self.check_framed()
        assert observe(fn, 12, 77) == (2, 8, 9)
        assert observe(fn, 6, 4) == (4, 6, 0)
        assert observe(fn, 3, 2) == (3, 3, 1)

    def test_rule_fallback_names(self):
        fn = self.export("""places: word
private first flag fail =>
  flag => 7
  fail
private second flag =>
  flag => 9
  fail
fn caller flag value -> a b accepted
  a = first(.., fail:value)?
  if try second(.., b) return a b 1
  return a value 0
""", [WORD, WORD])
        self.check_framed()
        assert observe(fn, 1, 5) == (7, 9, 1)
        assert observe(fn, 0, 5) == (5, 5, 0)

    def test_braced_rules(self):
        fn = self.export("""frame module rules;
fn caller(x:word, y:word) -> a:word, b:word, flag:word=0 {
  if x { y => x, y, 1; }
  return y, x;
}
""", [WORD, WORD])
        self.check_framed()
        assert observe(fn, 3, 5) == (3, 5, 1)
        assert observe(fn, 0, 5) == (5, 0, 0)

    def test_refusal_branch(self):
        source = """places: word
struct Diagnostic reason:word
private fn accept(take ticket:owner, mode) -> a b ! ticket, error:Diagnostic
  on fail error = Diagnostic(7)
  guard mode
  a = ticket[0]
  drop ticket
  b = mode
private fn consume(mode) -> x y ! x y
  x y = mode, 41
  guard mode
fn caller(mode) -> left right seen
  let ticket:owner
  owner.from ticket 13 ?
  reason = 23
  if !try accept(ticket, mode, first, second, error)
    place error.reason
    on fail drop(ticket)
    left = ticket[0]
    drop ticket
    right = reason
  else
    left right = first, second
  if !try consume(mode, x, y) return left, right, x +% y +% reason
  return left, right, x +% reason
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 0) == (13, 7, 64)
        assert observe(fn, 2) == (13, 2, 25)
        self.check_framed()

    def test_tuple_ranges(self):
        source = """places: word

private fn mixed(tag) -> small:u8, value:f64, mark
  return ..0, tag

record Pair first second:word derive copy forget
record Envelope pair:Pair derive copy forget

private fn unpack(envelope:&Envelope) -> first second
  return ..envelope.pair

private fn decline(tag) -> left right ! left right
  fail ..6

fn caller(data:bytes, mode) -> a b c
  first second last := 17, ..2
  first second last = ..3, first
  if mode == 1
    small value mark := mixed(mode)?
    return word(small), value.bits, mark
  if mode == 2 return ..0, data[0]
  if mode == 3
    low, high := ..-0.0
    return low.bits, high.bits, mode
  if mode == 5
    let left right
    if try invoke decline(mode, left, right)
      return ..0
    return left, right, mode
  if mode == 6
    envelope := Envelope(Pair(25,31))
    first second last = ..envelope.pair, first
    left, right := unpack(envelope)?
    return first +% left, second +% right, last
  if mode == 7
    envelope := Envelope(Pair(7,11))
    row := Pair(0,0)
    row.first, row.second = ..envelope.pair
    envelope.pair.first, envelope.pair.second = envelope.pair.second, envelope.pair.first
    row.first, last = unpack(envelope)?
    return row.first, row.second, last
  match mode
    4 => 1, ..9
    _ => first, second, last
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD])
        self.check_framed()
        data = (c.c_uint8 * 1)(42)
        expected = [(3, 3, 17), (0, 0, 1), (0, 0, 42), (1 << 63, 1 << 63, 3), (1, 9, 9), (6, 6, 5), (50, 62, 3), (11, 11, 7)]
        for mode, row in enumerate(expected):
            assert observe(fn, data, 1, mode) == row
        # The failing final operand leaves every output vacant.
        values = [WORD(i) for i in [12, 34, 56]]
        assert not fn(data, 0, 2, *(c.byref(v) for v in values))
        assert [v.value for v in values] == [12, 34, 56]

        path = self.work / "bad.vive"
        for invalid, message in [("..1, ..2", "one forwarded argument range"), ("..256, 0.0, tag", "outside u8")]:
            path.write_text(source.replace("..0, tag", invalid))
            check = [NATIVE, "export", path, "caller", "vive_caller"]
            self.assert_rejected(check, message)

    def test_result_cells(self):
        fn = self.export("""places: word
private fn order x y -> first last ! first last
  first last = x y
  if x < y return first last
  first last = last first
  fail first last
fn caller x y -> ok a b
  if try order(x y first last) return 1 first last
  return 0 first, last + 1
""", [WORD, WORD])
        assert observe(fn, 2, 7) == (1, 2, 7)
        assert observe(fn, 7, 2) == (0, 2, 8)
        self.check_framed()

    def test_tuple_columns(self):
        fn = self.export("""places: word
struct Pair lo hi
private fn step n => n +% 1
private fn visit edit n, valid -> next
  guard valid
  n +%= 1
  next = n
private fn revise edit x y count, active
  x y = visit(edit count, each [1 active])?
fn caller each:bytes active -> x y count
  p q = each[0], each [1]
  lo hi := step(each [p q])?
  lo = step(lo)?
  a b := Pair(each [lo hi] each [1 2])
  x y = each [a.lo b.lo] +% each [a.hi b.hi]
  x y = each [y x]
  count = 0
  if active == 2
    on fail
      first := step(count)?
      count +%= step(first)?
      goto again
    again:
    guard y <= count
    return
  if !try revise(x y count active) return
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 2)(7, 13)
        assert observe(fn, data, 2, 0) == (16, 10, 1)
        assert observe(fn, data, 2, 1) == (1, 2, 2)
        assert observe(fn, data, 2, 2) == (16, 10, 14)
        self.check_framed()

        source = self.source
        for expr, diagnostic in [
            ("each [1 2] + each [1 2 3]", ":3:22: S_SYNTAX: expected 2 cells in 'each', found 3"),
            ("each [1 18446744073709551616]", ":3:17: S_SYNTAX: integer does not fit in a word"),
        ]:
            source.write_text(f"places: word\nfn caller n -> x y\n  x y = {expr}\n")
            self.assert_rejected([NATIVE, "export", source, "caller", "vive_caller"], diagnostic)

    def test_return_order(self):
        fn = self.export("""places: word
fn bump edit pos -> result
  result = pos
  pos +%= 1
fn caller val n -> pos result input
  pos = n
  return pos, bump(edit pos)?, pos
""", [WORD])
        assert observe(fn, 5) == (5, 5, 6)
        self.check_framed()

    def test_partial_tuple(self):
        fn = self.export("""places: word
private fn accept n -> next
  guard n
  return n + 1
private fn revise edit x y z, n
  x y z = z, accept(n)?, x
fn caller n -> a b d
  a b d = 1 2 3
  if !try revise(a b d n) return
  return d, b +% 2, a
""", [WORD])
        assert observe(fn, 0) == (1, 2, 3)
        assert observe(fn, 4) == (1, 7, 3)
        self.check_framed()


if __name__ == "__main__":
    unittest.main()
