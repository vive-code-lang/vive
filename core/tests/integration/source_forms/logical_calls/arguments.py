"""Logical input order, default arguments, forwarding and loan roles."""
import ctypes as c
import unittest

from caller import BYTE, Caller, NATIVE, VIVE, WORD, observe


class Arguments(Caller):
    def test_consumed_argument(self):
        fn = self.export("""fn choose(edit key:word, take offered:word) -> id:word ! offered
  if key == 0
    key = 777
    offered = 889
    fail
  guard key != 1
  return key +% offered

fn accept(edit key:word, val initial:word) -> id:word
  return choose(edit key, move initial)?

fn caller(val n:word) -> saved key result:word
  key = n
  saved = 17
  if !try accept key saved id
    return saved, key, 0
  return saved, key, id
""", [WORD])
        assert observe(fn, 0) == (17, 777, 0)
        assert observe(fn, 1) == (17, 1, 0)
        assert observe(fn, 2) == (17, 2, 19)
        self.check_framed()

    def test_return_taken_owner(self):
        fn = self.export("""resource Packet id:word
private fn process(take msg:Packet) -> msg ! msg
  msg.id +%= 1
  if msg.id == 1 fail move msg
  return move msg
fn caller(n:word) -> sent accepted result:word
  current:Packet := Packet(n)
  if try process(move current)
    accepted = 1
  else
    accepted = 0
  unpack current result
  return n, accepted, result
""", [WORD])
        assert observe(fn, 0) == (0, 0, 1)
        assert observe(fn, 17) == (17, 1, 18)
        self.check_framed()

    def test_copy_only_value_across_disjoint_edit(self):
        fn = self.export("""record Row value:word derive copy
fn step(edit n:word):word
  n +%= 1
  return n
fn first(val row:Row, x:word):word
  unpack row saved
  return saved
pub fn caller(val n:word) -> saved original edited:word
  r := Row(n)
  result := first(r, step(edit n)?)?
  unpack r cost
  return result, cost, n
""", [WORD])
        assert observe(fn, 5) == (5, 5, 6)
        self.check_framed()

    def test_widened_frame(self):
        fn = self.export("""places: word
struct Row tag:u8
private fn advance(edit n:u8) -> previous
  previous = n
  n +%= 1
private fn price(current previous) -> value ! expired
  if !current fail previous
  return previous *% 256 +% current
fn caller(seed:u8) -> accepted value last
  row = Row(seed)
  if try price(row.tag,
    advance(edit row.tag)?, total, reason)
    return 1 total row.tag
  return 0 reason row.tag
""", [c.c_uint8])
        assert observe(fn, 7) == (1, 1799, 8)
        assert observe(fn, 0) == (0, 0, 1)
        assert observe(fn, 255) == (1, 65535, 0)
        self.check_framed()

    def test_computed_frame(self):
        fn = self.export("""places: word
private fn next(edit n) -> old
  old = n
  n +%= 1
private fn collect(edit hits, before, live, after, item:u8, flag:bool) -> value ! bad
  hits +%= 1
  if !flag fail 7
  return before +% live +% after +% word(item)
fn caller seed delta -> hits count result
  hits = 0
  count = seed
  on fail return hits count 99
  if try collect(edit hits, count +% 0, count, next(edit count)? + delta, u8(3), seed != 0, value, bad)
    return hits count value
  return hits count bad
""", [WORD, WORD])
        # Both operands capture count. Overflow happens after next edits
        # count and before collect can increment hits.
        assert observe(fn, 3, 2) == (1, 4, 14)
        assert observe(fn, 0, 2) == (1, 1, 7)
        assert observe(fn, 2**64 - 1, 1) == (0, 0, 99)
        self.check_framed()
        fn = self.export("""places: word
struct Row code amount:word

private fn quote(row:&Row, edit i) -> price
  i +%= 1
  guard row.code
  return row.amount

fn caller n -> price i branch
  let prices:Row[2] = .(Row(1 41), Row(0 17))
  i = n
  on fail return 0 i 2
  if try quote &prices[i] ..
    return price i 1
  return 0 i 0
""", [WORD])
        assert observe(fn, 0) == (41, 1, 1)
        assert observe(fn, 1) == (0, 2, 0)
        assert observe(fn, 2) == (0, 2, 2)
        self.check_framed()

    def test_default_inputs(self):
        fn = self.export("""places: word
type Second<A,B> = B
type Byte = Second<i16,u8>
struct Values detail:word

private sample(flag:Second<u8,bool>, x:Second<u8,f32>) =>
  guard flag
  return x.bits

private fn record_value(input, detail=0) =>
  return input +% detail

methods offset
private fn offset(x, delta:i16=-1, high low:Byte=0xff) =>
  return x +% (delta.bits & 255) +% word(high) +% word(low)

fn caller(input) -> a b c
  guard sample(input == 2, -0.5)? == 0xbf000000
  detail = 9
  values := Values(7)
  first = record_value(input)? +% record_value(..)? +% record_value(input, ..values)?
  second = offset(3)?
  last = input.offset(-2, 0)?
  return first second last
""", [WORD])
        assert observe(fn, 2) == (13, 768, 511)
        self.check_framed()

    def test_named_call_inputs(self):
        source = """places: word
arithmetic wrapping
private fn next(edit n) =>
  n += 1
  return n
private fn price(seed, fee=7, scale=2) =>
  return seed * 100 + fee * 10 + scale
fn caller(val seed) -> plain forwarded visits
  fee = seed
  plain = price(seed, scale: next(n: edit seed)?)?
  forwarded = price(.., scale: seed)?
  visits = seed
"""
        fn = self.export(source, [WORD])
        self.check_framed()
        assert observe(fn, 3) == (374, 474, 4)
        rejected = self.work / "missing.vive"
        rejected.write_text(source.replace("price(seed, scale:", "price(scale:"))
        self.assert_rejected([VIVE, "check", rejected], "missing required input 'seed'")

    def test_forwarded_defaults(self):
        (self.work / "rates.vive").write_text("""places: word
arithmetic wrapping
fn price(x, delta:i16=-1, fee=7) =>
  return 100 * x + (delta.bits & 255) + fee
fn bound(x, size=7) -> left right
  return x size
""")
        fn = self.export("""imports rates
places: word
arithmetic wrapping
methods price
struct Adjustment delta:i16
private fn next edit x -> current
  x += 1
  current = x

fn caller seed -> a b c
  x = seed
  first = price(.., next(edit x)?)?
  adjustment := Adjustment(2)
  second = x.price(..adjustment, fee: 5)?
  bound(..)?
  return first second, left + right
""", [WORD])
        assert observe(fn, 3) == (559, 407, 11)
        self.check_framed()

        fn = self.export("""import rates.vive
places: word
signature Input x
fn caller ..p:Input -> positional scoped custom
  a = price(p.x)?
  b = price(..p)?
  c = price(..p fee: 5)?
  return a b c
""", [WORD])
        assert observe(fn, 3) == (562, 562, 560)
        self.check_framed()

        fn = self.export("""record Input x:word derive copy forget
record Quote x:word fee:word=7 derive copy forget
fn charge(x:word, fee:word=7):word => x +% fee
pub fn caller(x:word) -> local projected override:word
  let fee:word
  row := Input(x)
  quote := Quote(..row)
  local = charge(..)?
  projected = charge(..row)?
  fee = 4
  override = charge(..quote, fee: fee)?
""", [WORD])
        assert observe(fn, 10) == (17, 17, 14)
        self.check_framed()

        bad = self.work / "bad.vive"
        for body, reason in [
            ("x =>\n  row := Bad(x, Box(x))\n  return cost(..row)?", "expected word, found Box"),
            ("..p:Fee => cost(..p)?", "has no member 'x'"),
            ("..p:Inputs => cost(..p fees: 1)?", "outside the forwarded range"),
            ("..p:Invalid => cost(..p)?", "expected word, found Box"),
            ("fee => cost(..)?", "no visible place 'x'"),
        ]:
            bad.write_text("""places: word
arithmetic wrapping
struct Box x
struct Bad x:word fee:Box
signature Inputs x
signature Fee fee
signature Invalid x, fee:Box
fn cost(x, fee=7) => x + fee
fn caller """ + body + "\n")
            self.assert_rejected([VIVE, "check", bad], reason)

    def test_alias_order(self):
        fn = self.export("""type Count = word
type Ready = bool

private fn enabled(flag:word) -> :Ready = flag != 0

private fn bump(edit n:Count, edit ready:Ready) -> :word
  n = 8
  ready = !ready
  return n

private fn combine(n:Count, ok:Ready, delta:word) -> :word
  guard ok
  return n + delta

fn caller(flag:word) -> result current changed:word
  let n:Count = enabled(flag)?
  let ready:Ready = flag != 0
  on fail return 0 n ready
  part := combine(n, ready, bump(edit n ready)?)?
  return part n ready
""", [WORD])
        assert observe(fn, 1) == (9, 8, 0)
        assert observe(fn, 0) == (0, 8, 1)
        self.check_framed()

    def test_computed_literal_context(self):
        source = """type Id<T> = T
private fn first<T>(a b:Id<T>) -> value:T = a
private fn last<T>(a b:Id<T>) -> value:T = b
private fn next(edit seen:word, n:word) -> item:u16
  seen++
  return u16(n)?
fn caller(n:word) -> seen total fraction:word
  seen = 0
  on fail return seen 11 12
  item := last(a: 9, b: next(edit seen, n)?)?
  row := [first(1.5, f32(2))?, 2.5]
  return seen, word(item +% 1), row[0].bits
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 65535) == (1, 0, 0x3fc00000)
        assert observe(fn, 65536) == (1, 11, 12)
        self.check_framed()

        bad = self.work / "bad.vive"
        bad.write_text(source.replace("a: 9,", "a: 65536,"))
        self.assert_rejected([VIVE, "check", bad], "outside u16")

    def test_computed_constructor_context(self):
        fn = self.export("""struct Cell value:u16
struct Pair<T> a b:T
private fn first<T>(a b:T) -> v:T = a
private fn next(edit seen:word, n:word) -> c:Cell
  seen++
  return Cell(n)?
fn caller(n:word) -> seen total last:word
  seen = 0
  on fail return seen 11 12
  cells := [.(n)?, next(edit seen, n)?]
  pair := Pair(next(edit seen, n)?, .(4))
  top := first(a: .(9), b: next(edit seen, n)?)?
  grid := [[1 2], [cells[0].value pair.b.value]]
  return seen, word(grid[1][0] +% grid[0][1]), word(top.value +% grid[1][1])
""", [WORD])
        assert observe(fn, 65535) == (3, 1, 13)
        assert observe(fn, 65536) == (0, 11, 12)
        self.check_framed()

    def test_generic_result_width(self):
        fn = self.export("""private fn second<T>(a b:T) -> value:T = b
fn caller(n:word) -> narrow wide original:word
  item := u16(n)?
  u := second(9, item)? +% 1
  w:word := second(9, item)? +% 1
  return word(u +% 1), w +% 1, word(item)
""", [WORD])
        assert observe(fn, 65534) == (0, 65536, 65534)
        assert observe(fn, 65535) == (1, 1, 65535)

    def test_indexed_receiver_arguments(self):
        fn = self.export("""struct Pair<A,B> left:A right:B
methods first
private fn first<A,B>(left:A, right:B):A = left
fn caller(word:word):word
  row:u16[2] := .(13,word)?
  item:u16[2] := row.first<u16[2],word>(word)?
  return sizeof<Pair<word[2],u8>>() +% word(item[1])
""", [WORD])
        assert observe(fn, 17)[0] == 41
        self.check_framed()

    def test_generic_dimensions(self):
        fn = self.export("""codes Width = First Last
table cutoff word
  9
end
struct Sample value:word
private fn keep<T>(value:T) -> out:T = value
private fn choose(a b:bool):word
  if a && b return 42
  return 0
fn caller(n:word) -> size second both:word
  cells:u16[2] := .(9,2)
  copy := keep<u16[Width.len]>(cells)?
  row := Sample(n)
  score := choose(n < cells[0], n > (1))?
  guard choose(Width.len < cutoff[0], word.max > (1))? == 42
  guard choose(word.min < 9.bits[0], Width.len > (1))? == 42
  return sizeof<u16[Width.len+1][2]>(), word(copy[1]), score +% choose(row.value < cutoff[0], 4 > (1))?
""", [WORD])
        assert observe(fn, 1) == (12, 2, 42)
        assert observe(fn, 2) == (12, 2, 84)
        assert observe(fn, 9) == (12, 2, 0)
        self.check_framed()

    def test_generic_order(self):
        fn = self.export("""private fn first<A,T>(owner:A, n y:T) -> value:T = n
private fn keep<A,T>(owner:A, edit n:T, next:T) -> saved:T
  let change = fn() -> value:T
    n = next
    return n
  return first(.., change()?)?
fn caller(seed:word) -> before after count:word
  let data:buffer<word> = ..0
  using data
  let n:word = seed
  before = keep(data, edit n, 8)?
  return before n data.len
""", [WORD])
        assert observe(fn, 1) == (1, 8, 0)
        self.check_framed()

    def test_grouped_input(self):
        fn = self.export("""places: word
struct Counter count:word
private fn step edit counter:Counter -> result
  counter.count += 1
  guard counter.count != 3
  return counter.count

fragment Twice dst value local box
  box := 10
  dst = box * value + value
fragment When(dst, value)
  if !dst
    expand Twice ..
fragment Apply(dst, box, saved:expr)
  expand When dst (step(edit box)? + saved)

family Program(name, initial)
  fn name start skip -> state result good
    box := Counter(initial)
    score := skip
    on fail goto failed
    expand Apply(score, box, box.count)
    return box.count, score, 1
    failed:
    return box.count, score, 0
instantiate Program(caller, (start))
""", [WORD, WORD])
        assert observe(fn, 2, 1) == (2, 1, 1)
        assert observe(fn, 3, 0) == (5, 78, 1)
        assert observe(fn, 1, 0) == (3, 0, 0)
        self.check_framed()

    def test_tested_operands(self):
        fn = self.export("""places: word
private fn add(edit count, x)
  count += x
private fn adjust(edit count, x) -> next
  invoke add count x ?
  guard x
  next = count
fn caller(flag) -> result used mark
  count total = ..0
  first second = 1, flag
  static for {n} in [first, second]
    if try adjust count {n} value then invoke add total value ?
  if !try adjust count flag final return total, count, 7
  return total, count, final
""", [WORD])
        assert observe(fn, 0) == (1, 1, 7)
        assert observe(fn, 2) == (4, 5, 5)
        self.check_framed()

    def test_positional_groups(self):
        source = """places: word
struct Pair left right:word
private fn ordered x y
  guard x < y
private fn reverse edit x y
  x y = y, x
private fn difference x y -> d = y - x
fn caller a b ab -> pass delta bound
  if try ordered(a b)
    row := Pair(b a)
    static for access in [edit]
      reverse(access row.left row.right)?
    return 1, difference(row.left row.right)?, max(b -a, ab)
  return 0, 0, ab
"""
        fn = self.export(source, [WORD] * 3)
        assert observe(fn, 2, 7, 0) == (1, 5, 5)
        assert observe(fn, 7, 2, 9) == (0, 0, 9)
        self.check_framed()

        path = self.work / "one.vive"
        path.write_text(source.replace("ordered x y\n  guard x < y", "ordered x\n  guard x"))
        self.assert_rejected([VIVE, "check", path], "'ordered' expects 1 arguments")

    def test_range_groups(self):
        source = """places: word
struct Triple a b c
struct Pair a c

private fn digits a b c -> n = a * 100 + b * 10 + c
private fn pack_digits ready -> a b c ! a b c
  if !ready fail ..2 1
  return 3 ..0

fn caller ready -> code fallback tail
  row := Triple(1 ..0 c: 3)
  if try pack_digits(ready a b c)
    set row(b: a c: 4)
  view := Pair(row.a row.c)
  first := digits(.. row)?
  second := digits(.. b: row.c c: 9)?
  return first second, digits(row.a ..)? + digits(..view, b: b, c: c)?
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 1) == (134, 349, 200)
        assert observe(fn, 0) == (103, 239, 242)
        self.check_framed()

    def test_projected_ranges(self):
        # The first range edits a member. The second lends the whole mobile pair.
        source = """mobile record Pair high low:word
mobile record Packet bounds:Pair
record Span tag low high:word scale:u8 derive copy forget

private fn advance(edit low:word, high step:word) -> next:word
  low += high * step
  return low

private fn price(..bounds:&Pair, base:word) -> result:word
  return low * 10 + high + base

fn caller(left right:word) -> a b c:word
  using packet := Packet(Pair(right, left))
  place packet.bounds
  span := Span(1, ..bounds, 3)
  base := advance(..packet.bounds, 2)?
  total := price(..packet, base)?
  return span.low, span.high, total + word(span.scale)
"""
        fn = self.export(source, [WORD, WORD])
        self.check_framed()
        assert observe(fn, 3, 2) == (3, 2, 82)
        bad = self.work / "bad.vive"
        for example, why in [
            (source.replace("1, ..bounds", "1, ..packet"), "has no field 'low'"),
            (source.replace("price(..packet, base)", "price(..packet, base: advance(..bounds, 1)?)"),
             "overlaps a live loan"),
            (source.replace("price(..packet, base)", "price(..packet, ..bounds)"), "expected one forwarded"),
            (source.replace("price(..bounds:&Pair", "price(take ..bounds:Pair"), "Pass 'move"),
            (source.replace("  base := advance(..packet.bounds", "  held := &packet.bounds\n  base := advance(..held"),
             "may write back"),
        ]:
            bad.write_text(example)
            self.assert_rejected([NATIVE, "export", bad, "caller", "vive_caller"], why)

    def test_projected_input_paths(self):
        fn = self.export("""signature Rate base:word fee:word=3
record Amount base:word derive copy forget
record Price item(base):Amount derive copy forget
record Order price:Price derive copy forget
fn charge(..price:Rate):word => price.base +% price.fee
pub fn caller(n:word) -> cost special flat:word
  row := Order(Price(Amount(n)))
  return charge(..row)?, charge(..row, price.fee: 4)?, charge(..row, price.base: 2)?
""", [WORD])
        assert observe(fn, 10) == (13, 14, 5)
        self.check_framed()

    def test_forwarded_role_paths(self):
        charge = """signature Rate(edit base:word, fee:word=3)
record Price base fee:word derive copy forget
fn charge(..price:Rate) -> total:word
  price.base +%= price.fee
  return price.base
"""
        fn = self.export(charge + """fn send(vvarg_5_price_4_base:word):word => vvarg_5_price_4_base
fn relay(..price:Rate):word => send(vvarg_5_price_4_base: charge(..)?)?
pub fn caller(seed:word) -> a b c:word
  price := Price(seed, 77)
  a = charge(..)?
  invoke charge(.., b)?
  c = relay(edit price.base, price.fee)?
""", [WORD])
        assert observe(fn, 10) == (13, 16, 19)
        self.check_framed()
        self.source.write_text(charge + "pub fn caller(val vvarg_5_price_4_base:word):word => charge(..)?\n")
        self.assert_rejected([VIVE, "check", self.source], "no visible place 'price.base'")

    def test_named_range_inputs(self):
        source = """record Pair before after:word derive copy forget
record Row tag before middle after tail:word derive copy forget

private fn Pair_advance(edit pair:Pair) -> value:word
  pair.before += 20
  pair.after += 1
  return 6

private fn encode(before middle after:word) -> value:word
  return before * 100 + middle * 10 + after

private fn Pair_score(pair:Pair, first:word, scale:u8, step:f32, last:word) -> value:word
  guard step.bits == 0x40400000
  return pair.after + first + word(scale) + last

private fn tick(edit log:mutbytes) -> value:word
  next := log[0] + 1
  log[0] = next
  guard next != log[1]
  return next

fn caller(before after:word, edit log:mutbytes) -> a b c:word
  pair := Pair(..)
  row := Row(1, ..pair, middle: pair.advance()?, 2)
  filled := Row(..7, before: row.before, after: pair.after)
  x := encode(..row)?
  y := encode(.., before: tick(edit log)?, middle: tick(edit log)?)?
  z := encode(..0, middle: pair.score(..3, 5)?)?
  tick(.., log: edit log)?
  return x, y, z + filled.tag + filled.before + filled.middle + filled.after + filled.tail
"""
        fn = self.export(source, [WORD, WORD, BYTE, c.c_size_t])
        self.check_framed()
        log = (c.c_uint8 * 2)()
        # The left input is read before advance. The right input sees its edit.
        assert observe(fn, 3, 4, log, 2) == (365, 124, 189)
        assert log[0] == 3
        for stop in (1, 2, 3):
            log[0], log[1] = 0, stop
            values = [WORD(9) for _ in range(3)]
            assert not fn(3, 4, log, 2, *(c.byref(v) for v in values))
            assert log[0] == stop and all(v.value == 9 for v in values)
        bad = self.work / "bad.vive"
        for operand, diagnostic in [
            ("tag: 1", "outside the forwarded range"),
            ("tail: 1", "outside the forwarded range"),
            ("middle: 1, middle: 2", "unique names"),
            ("after: 1, middle: 2", "declaration order"),
            ("0, middle: 1", "immediately follow"),
            ("middle: Pair_advance(pair)?", "edit"),
            ("middle: tick(..0)?", "edit"),
            ("middle: pair.score(..256, 5)?", "outside u8"),
        ]:
            bad.write_text(source.replace("middle: pair.advance()?", operand))
            self.assert_rejected([VIVE, "check", bad], diagnostic)

    def test_fresh_range_inputs(self):
        fn = self.export("""record Pair left:word right:word derive copy forget
private fn second<T>(val a:T, val b:T) -> row:T = b
private fn count<T>(edit rows:slots<T>, take item:T, extra:u32, take spare:slots<T>, value:word) -> n:word
  using on fail item
  drop spare
  slots.reserve rows 1 ?
  slots.put rows 0 item ?
  return value +% extra.bits
fn caller(divisor:word) -> a:word b:word c:word
  seed := Pair(4, 9)
  row := second(seed, ..0)?
  using rows:slots<buffer<Pair>> = ..0
  n := count(edit rows, ..0, 7 / divisor)?
  return row.left, rows[0].len, n
""", [WORD])
        self.check_framed()
        assert observe(fn, 1) == (0, 0, 7)
        values = [WORD(9) for _ in range(3)]
        assert not fn(0, *(c.byref(v) for v in values))
        assert all(v.value == 9 for v in values)

    def test_input_groups(self):
        source = """places: word
static for rank in [0, 1]
  places lane{rank}:mutbytes
  signature Bank{rank}(edit lane{rank}, val index{rank},)
signature Banks ..Bank0 ..Bank1
signature Transfer ..Banks -> first last ! first
private fn exchange: Transfer
  first = 7
  index0 += 1
  lane0[index0] = 42
  last = lane1[index1]
fn caller ..Banks -> a b c
  if try invoke exchange(lane0,index0,lane1,index1,a,b)
    return a, b, index0
  return a, 99, index0
"""
        fn = self.export(source, [BYTE, c.c_size_t, WORD] * 2)
        left, right = (c.c_uint8 * 2)(), (c.c_uint8 * 1)(9)
        assert observe(fn, left, 2, 0, right, 1, 0) == (7, 9, 0)
        left[1] = 0
        assert observe(fn, left, 2, 0, right, 1, 1) == (7, 99, 0)
        assert left[1] == 42
        for signature in ("signature Frame(x, ?hidden)", "signature Frame(x) -> y"):
            path = self.work / "bad.vive"
            path.write_text(f"places: word\n{signature}\nfn f(..Frame) -> y = x\n")
            self.assert_rejected([VIVE, "check", path], "inputs only")

    def test_read_integer_reference(self):
        fn = self.export("""type Delta = i16
private fn read(src:&Delta): Delta = src
fn caller(src:&Delta, low:&u8) -> signed byte less:word
  x := read(src)?
  let y:u8 = low
  return x.bits, word(y), x < 0
""", [c.POINTER(c.c_int16), BYTE])
        assert observe(fn, c.byref(c.c_int16(-300)), c.byref(c.c_uint8(255))) == (WORD(-300).value, 255, 1)
        self.check_framed()

    def test_convert_integer_reference(self):
        source = """type Delta = i16
private fn read(src:&Delta): i32 = src
private fn add(x y:i32): i32 = x + y
fn caller(low:&Delta, high:&u16) -> a b c:word
  x := read(low)?
  y := add(low, i32(high))?
  z := u8(high)?
  return x.bits y.bits z
"""
        fn = self.export(source, [c.POINTER(c.c_int16), c.POINTER(c.c_uint16)])
        low = c.byref(c.c_int16(-300))
        assert observe(fn, low, c.byref(c.c_uint16(255))) == (WORD(-300).value, WORD(-45).value, 255)
        assert not fn(low, c.byref(c.c_uint16(256)), *(c.byref(WORD()) for _ in range(3)))
        self.check_framed()
        self.source.write_text(source.replace("z := u8(high)?", "z:u8 := high"))
        self.assert_rejected([VIVE, "check", self.source], "'z' expects u8", "u16", "u8(high)")

    def test_lend_read_only_scalar(self):
        fn = self.export("""private fn read(src:&word): word = src
private fn add(x y:word): word
  first := read(&x)?
  guard first
  return first +% y
fn caller(n:word) -> a b c:word
  on fail return 0 0 n
  twice := add(n n)?
  fixed := add(4 4)?
  return twice fixed n
""", [WORD])
        assert observe(fn, 0) == (0, 0, 0)
        assert observe(fn, 7) == (14, 8, 7)
        self.check_framed()

    def test_read_returned_integer_reference(self):
        fn = self.export("""record Box<T> value:T
private fn get<T>(box:&Box<T>) -> out:&T@box = &box.value
private fn wide(n:i16): i32
  using box := Box<i16>(n)
  return get(&box)?
fn caller(n:i16) -> a b c:word
  widened := wide(n)?
  using box := Box<i16>(n)
  using saved := Box<i32>(0)
  saved.value = get(&box)?
  x:i32 := get(&saved)?
  box.value += 1
  on fail return widened.bits x.bits 0
  y := word(get(&box)?)?
  return widened.bits x.bits y
""", [c.c_int16])
        assert observe(fn, 17) == (17, 17, 18)
        assert observe(fn, -300) == (WORD(-300).value, WORD(-300).value, 0)
        self.check_framed()

    def test_borrowed_role(self):
        fn = self.export("""places: word
struct Meter value:word
signature edit: meter(value):Meter other:Meter

private increment meter amount
  value += amount

private sample threshold &meter other -> result
  other.value += value
  guard value >= threshold
  return value

private inspect(&meter, offset:word) => value + offset

fn caller amount threshold -> observed side current
  meter := Meter(1)
  other := Meter(0)
  increment(..)?
  view := &meter
  if try sample threshold view other result
    return result, other.value, meter.value
  after = inspect(&meter, 100)?
  return after, other.value, meter.value

""", [WORD, WORD])
        assert observe(fn, 2, 3) == (3, 3, 3)
        assert observe(fn, 2, 4) == (103, 3, 3)
        self.check_framed()
        bad = self.work / "bad.vive"
        for declaration, body, diagnostic in [
            ("signature edit: meter(value):Meter", "value = 0", "is read-only"),
            ("places: word", "return", "missing named type for borrowed input 'meter'"),
        ]:
            bad.write_text(f"struct Meter value:word\n{declaration}\nfn wrong &meter\n  {body}\n")
            self.assert_rejected([VIVE, "check", bad], diagnostic)


if __name__ == "__main__":
    unittest.main()
