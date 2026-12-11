"""Read failure payloads inside a Core caller before crossing the public C ABI."""
import ctypes as c
import json
from pathlib import Path
import os
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[4]
CORE = ROOT / "core"
WORD = c.c_uint64
OUT = c.POINTER(WORD)
BYTE = c.POINTER(c.c_uint8)


def export(work, text, inputs):
    src = work / "caller.vive"
    src.write_text(text)
    unit = work / "caller.c"
    with unit.open("wb") as out:
        subprocess.run([CORE / ".lake/build/bin/nativeC", "export", src, "caller", "vive_caller"],
                       stdout=out, check=True)
    lib = work / "caller.so"
    subprocess.run([os.getenv("CC", "cc"), "-O2", "-shared", "-fPIC", "-I", CORE / "runtime",
                    unit, "-o", lib], check=True)
    fn = c.CDLL(str(lib)).vive_caller
    fn.argtypes = inputs + [OUT, OUT, OUT]
    fn.restype = c.c_bool
    return fn


def observe(fn, *inputs):
    values = [WORD(999) for _ in range(3)]
    assert fn(*inputs, *(c.byref(v) for v in values))
    return tuple(v.value for v in values)


def check_consumed_argument(work):
    fn = export(work, """fn choose(edit key:word, take offered:word) -> id:word ! offered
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
    check_framed(work)


def check_repeated_result(work):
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
    fn = export(work, source, [WORD])
    assert observe(fn, 5) == (6, 3, 2)
    check_framed(work)
    src = work / "bad.vive"
    for bad, reason in [
        (source.replace("refused += 1", "refused += part"), "not definitely live"),
        (source.replace("  for i", "  part = 9\n  for i"), "must be vacant"),
    ]:
        src.write_text(bad)
        result = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", src, "caller", "vive_caller"],
                                capture_output=True, text=True)
        assert result.returncode and reason in result.stderr, result.stderr


def check_widened_frame(work):
    fn = export(work, """places: word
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
    assert observe(fn, 7) == (1, 1800, 8)
    assert observe(fn, 255) == (0, 255, 0)
    check_framed(work)


def check_computed_frame(work):
    fn = export(work, """places: word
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
    # A named place observes the later edit at dispatch. The computed
    # first operand captures the incoming value. Operand overflow occurs
    # after next edits count and before collect can increment hits.
    assert observe(fn, 3, 2) == (1, 4, 15)
    assert observe(fn, 0, 2) == (1, 1, 7)
    assert observe(fn, 2**64 - 1, 1) == (0, 0, 99)
    check_framed(work)
    loan = work / "loan"
    loan.mkdir()
    fn = export(loan, """places: word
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
    check_framed(loan)


def check_forwarded_results(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_vacant_tuple_paths(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_wide_call(work):
    names = " ".join(f"x{i}" for i in range(128))
    args = ", ".join("seed" if i % 2 else str(i) for i in range(128))
    fn = export(work, f"""defaults word wrapping
signature Row val {names}
private fn pick(edit seen, part:bytes, ..r:Row) -> value
  seen += 1
  guard r.x1 != 0
  return r.x127 + part[0] + r.x2
fn caller data:bytes seed -> seen value old
  seen = 0
  if try pick(edit seen, data[seed,1], {args}, item)
    return seen item seed
  return seen 99 seed
""", [BYTE, WORD, WORD])
    data = (c.c_uint8 * 2)(5, 6)
    assert observe(fn, data, 2, 1) == (1, 9, 1)
    assert observe(fn, data, 2, 0) == (1, 99, 0)
    assert observe(fn, data, 2, 2) == (0, 99, 2)


def check_result_index(work):
    fn = export(work, """places: word
private fn head window:bytes => window[0]
fn caller data:bytes n -> final total count
  index sum = ..0
  for i in ..n
    index = head(data[index,1])?
    sum += index
  return index sum n
""", [BYTE, WORD, WORD])
    data = (c.c_uint8 * 3)(2, 0, 1)
    assert observe(fn, data, len(data), 4) == (2, 5, 4)


def check_default_results(work):
    fn = export(work, """places: word
private fn next x =>
  guard x
  return x +% 1
private fn full x -> key, note width = 0, x, 8
codes Packet
  Header=5
end
private fn decode x -> value:word delta:i8=-2 ! offset:word reason:u8[Packet::Header + 1]
  if x == 0 fail 5, ..0
  return x
fn caller mode x -> key, note width=13
  if mode == 0 return next(x)?
  if mode == 1 return full(x)?
  if mode == 2 return x ..0
  if mode == 3
    key = x
    note = 6
    width = 7
    return
  if mode == 5
    if try decode(x, value, delta, offset, reason)
      return value, delta.bits & 255, 0
    return offset, reason.len, 1
  if mode == 6 return x 6
  fail
""", [WORD, WORD])
    assert observe(fn, 0, 4) == (5, 13, 13)
    assert observe(fn, 1, 4) == (0, 4, 8)
    assert observe(fn, 2, 4) == (4, 0, 0)
    assert observe(fn, 3, 4) == (4, 6, 7)
    assert observe(fn, 5, 4) == (4, 254, 0)
    assert observe(fn, 5, 0) == (5, 6, 1)
    assert observe(fn, 6, 4) == (4, 6, 13)
    for mode, x in [(0, 0), (4, 4)]:
        outputs = [WORD(v) for v in (23, 45, 67)]
        assert not fn(mode, x, *(c.byref(v) for v in outputs))
        assert [v.value for v in outputs] == [23, 45, 67]

    for results, values, error in [
        ("x y, z=3", "1", "expected 3 return values"),
        ("x, y:f32=-0", "1", "integer result in range"),
        ("x, y:i8=128", "1, 0", "integer result in range"),
    ]:
        src = work / "bad.vive"
        src.write_text(f"places: word\nfn caller tag -> {results}\n  return {values}\n")
        rejected = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", src, "caller", "vive_bad"],
                                  capture_output=True, text=True)
        assert rejected.returncode and error in rejected.stderr, rejected


def check_default_inputs(work):
    fn = export(work, """places: word
type Second<A,B> = B
type Byte = Second<i16,u8>
struct Values detail:word

private sample(flag:Second<u8,bool>, x:Second<u8,f32>) =>
  guard flag
  return x.bits

private fn record_value(input, detail=0) =>
  input +% detail

private fn offset(x, delta:i16=-1, high low:Byte=0xff) =>
  x +% (delta.bits & 255) +% word(high) +% word(low)

fn caller(input) -> a b c
  guard sample(input == 2, -0.5)? == 0xbf000000
  detail = 9
  values := Values(7)
  first = record_value(input)? +% record_value(..)? +% record_value(input, ..values)?
  second = offset(3)?
  last = input.offset(-2, 0)?
  return first second last
""", [WORD])
    assert observe(fn, 2) == (22, 768, 511)
    check_framed(work)


def check_named_call_inputs(work):
    source = """defaults word wrapping
private fn next(edit n) =>
  n += 1
  return n
private fn price(seed, fee=7, scale=2) =>
  seed * 100 + fee * 10 + scale
fn caller(val seed) -> plain forwarded visits
  fee = seed
  plain = price(seed, scale: next(n: edit seed)?)?
  forwarded = price(.., scale: seed)?
  visits = seed
"""
    fn = export(work, source, [WORD])
    check_framed(work)
    assert observe(fn, 3) == (374, 434, 4)
    rejected = work / "missing.vive"
    rejected.write_text(source.replace("price(seed, scale:", "price(scale:"))
    result = subprocess.run([CORE / ".lake/build/bin/vive", "check", rejected], capture_output=True)
    assert result.returncode == 1 and b"missing required input 'seed'" in result.stderr, result.stderr


def check_forwarded_defaults(work):
    (work / "rates.vive").write_text("""defaults word wrapping
fn price(x, delta:i16=-1, fee=7) =>
  100 * x + (delta.bits & 255) + fee
fn bound(x, size=7) -> left right
  return x size
""")
    fn = export(work, """imports rates
defaults word wrapping
struct Adjustment delta:i16
private fn next edit x -> current
  x += 1
  current = x

fn caller seed -> a b c
  x = seed
  first = price(.., next(edit x)?)?
  ..adjustment := Adjustment(2)
  second = x.price(.. fee: 5)?
  bound(..)?
  return first second, left + right
""", [WORD])
    assert observe(fn, 3) == (559, 407, 11)
    check_framed(work)

    grouped = work / "grouped"
    grouped.mkdir()
    fn = export(grouped, """import ../rates.vive
places: word
signature Input x
fn caller ..p:Input -> positional scoped custom
  a = price(p.x)?
  b = price(..p)?
  c = price(..p fee: 5)?
  return a b c
""", [WORD])
    assert observe(fn, 3) == (562, 562, 560)
    check_framed(grouped)

    bad = work / "bad.vive"
    for body, reason in [
        ("x =>\n  let fee:word\n  return cost(..)?", "not definitely live"),
        ("x =>\n  fee := x\n  amount := move fee\n  return cost(..)?", "not definitely live"),
        ("x =>\n  fee := Box(x)\n  return cost(..)?", "expected word, found Box"),
        ("x =>\n  row := Bad(x, Box(x))\n  return cost(..row)?", "expected word, found Box"),
        ("x =>\n  p := Box(x)\n  return cost(..p)?", "has no field 'fee'"),
        ("x =>\n  p := Box(x)\n  return cost(..p ..)?", "no visible place 'fee'"),
        ("..p:Fee => cost(..p)?", "has no member 'x'"),
        ("..p:Inputs => cost(..p fees: 1)?", "outside the forwarded range"),
        ("..p:Invalid => cost(..p)?", "expected word, found Box"),
        ("x ..p:Fee =>\n  fee = 2\n  return cost(x, ..p ..)?", "ambiguous 'fee'"),
        ("fee => cost(..)?", "no visible place 'x'"),
    ]:
        bad.write_text("""defaults word wrapping
struct Box x
struct Bad x:word fee:Box
signature Inputs x
signature Fee fee
signature Invalid x, fee:Box
fn cost(x, fee=7) => x + fee
fn caller """ + body + "\n")
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True, text=True)
        assert result.returncode and reason in result.stderr, result.stderr


def check_selected_window(work):
    source = """places: word
type Wire = bytes<f32be>
struct Step value:word

private step edit cut -> result:Step
  cut += 1
  return Step(cut)
private fn measure(left:Wire, a, right:Wire, b) -> code
  return left.len * 1000 + a * 100 + right.len * 10 + b
private fn borrow(data:Wire) -> row:bytes@data = data.bytes
private fn lend(data:Wire) -> row:Wire@data = data[..]

fn caller(data:Wire) -> code bits size
  cut := 1
  result = measure(lend(data)?[..cut], step(edit cut)?.value, borrow(data)?.f32be[..cut], step(edit cut)?.value)?
  value := 1.0 + borrow(data)?.f32be[..1][0]
  return result, value.bits, cut
"""
    fn = export(work, source, [BYTE, c.c_size_t])
    data = (c.c_uint8 * 8)(0x3f, 0x80)
    assert observe(fn, data, len(data)) == (1223, 0x40000000, 3)
    check_framed(work)


def check_result_selection(work):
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
    fn = export(work, source, [WORD, BYTE, c.c_size_t])
    check_framed(work)
    values = (c.c_uint8 * 2)(7, 8)
    assert observe(fn, 2, values, 2) == (233, 8, 4)
    longer = (c.c_uint8 * 6)(7, 8)
    assert observe(fn, 2, longer, 6) == (233, 7, 7)
    assert observe(fn, 0, values, 0) == (1, 0, 0)
    assert observe(fn, 2, values, 1) == (3, 0, 0)
    assert observe(fn, 254, values, 2) == (255, 0, 0)


def check_call_assignment(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_indexed_call_assignment(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_alias_order(work):
    fn = export(work, """type Count = word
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
    check_framed(work)


def check_integer_choices(work):
    fn = export(work, """private fn first<T>(value cue:T) -> r:T = value
fn caller(flag:word) -> wide small ok:word
  let mask:u32 = if flag then u32.max else 0
  let zero:u8 = 0
  x := first(if flag then 255 else 7, zero)?
  on fail return mask.bits, x.bits, 0
  let y:u8 = if flag then x else x / zero
  return mask.bits, y.bits, 1
""", [WORD])
    assert observe(fn, 1) == (0xffffffff, 255, 1)
    assert observe(fn, 0) == (0, 7, 0)
    check_framed(work)


def check_inferred_choices(work):
    fn = export(work, """fn caller(flag raw:word, small:i8) -> wide low bits:word
  left := if flag then small else -2
  selected := if flag then f32.from_bits(raw)? else -0.0
  return (if flag then left else i16(256)).bits, left.bits, selected.bits
""", [WORD, WORD, c.c_int8])
    assert observe(fn, 1, 0x7fc00003, -4) == (WORD(-4).value, WORD(-4).value, 0x7fc00003)
    assert observe(fn, 0, 1 << 40, 0) == (256, WORD(-2).value, 0x80000000)
    check_framed(work)


def check_generic_order(work):
    fn = export(work, """private fn first<A,T>(owner:A, n y:T) -> value:T = n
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
    check_framed(work)


def check_inline_statement(work):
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
    fn = export(work, source, [BYTE, c.c_size_t, WORD, WORD])
    data = (c.c_uint8 * 3)(4, 5, 6)
    assert observe(fn, data, 3, 0, 99) == (2, 0, 1)
    assert list(data) == [4, 5, 6]
    assert observe(fn, data, 3, 1, 0) == (1, 3, 1)
    assert observe(fn, data, 3, 1, 1) == (1, 0, 2)
    assert observe(fn, data, 3, 1, 2) == (1, 0, 3)
    assert list(data) == [1, 1, 1]


def check_nested_static_rows(work):
    fn = export(work, """static codes Level =
  static for n in [3]
    static for {n} in ..{n}
      Item{n}={n}
    static for value in [n]
      Count=value
family Reads Count
  static for member in Level
    fn score_{member} -> out:word = Count
instantiate Reads 7
fn caller -> item count score:word
  return Level::Item2, Level::Count, score_Count()?
""", [])
    assert observe(fn) == (2, 3, 7)


def check_named_literal_rows(work):
    rows = work / 'rows.vive'
    rows.write_text("""static table Measures
  expand left 1, (expand, right, 3)
  /* ignore
static table Hidden
  */
  expand left 1
""")
    (work / 'metric.vive').write_text("""imports rows
fragment Member prefix
  static for suffix in [
    ..body
  ]
    {prefix}_{suffix}
fragment AddMeasures score collection
  static for _ value scale in collection
    score +%= value *% scale
family Metric name collection
  private name left right:word -> score:word
    score = 0
    expand AddMeasures score collection
""")
    source = """imports metric
places: word
static codes Sample lookup sample_id
  static for i, _ _ _ in Measures
    expand Member slot_{i}
      low,
      at_{i}
end
instantiate Metric measure Measures
fn caller val n -> forward reverse last
  chosen = sample_id("slot_2_at_2")?
  forward = measure(n 3)?
  left right = 3 n
  reverse = 0
  static expand _ item weight in Measures
    reverse +%= item *% weight
  return forward reverse chosen
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 5) == (19, 21, 5)
    check_framed(work)

    operators = """defaults word wrapping
static table Steps
  +% 1, (*%, 2), ^ 3
fragment Apply table score
  static for combine factor in table
    score combine= factor +% 1

fn caller val n -> first second hits
  first = n
  expand Apply Steps first
  expand Apply [(+%,3)] first
  second hits = 0 0
  static for op in [+, *]
    second += 10 op 2 * 3
  static for test in [< <= ==]
    hits += n test 4
  return first second hits
"""
    cell_dir = work / "operators"
    cell_dir.mkdir()
    fn = export(cell_dir, operators, [WORD])
    assert observe(fn, 4) == (26, 76, 2)
    assert observe(fn, 5) == (21, 76, 0)
    check_framed(cell_dir)

    (work / 'other.vive').write_text('static table Measures\n  right right 4\n')
    cases = [
        (source.replace('imports metric', 'imports metric other'), "ambiguous collection 'Measures'"),
        ('codes Measures = a b\n' + source, "ambiguous collection 'Measures'"),
        (source.replace('_ item weight in', 'item weight in'), "has 3 columns, found 2 binders"),
        ('static table Broken\n  left 1, right\n' + source, 'expected 2 columns in static table row, found 1'),
        (operators.replace('combine factor in', 'combine in'), 'has 2 columns, found 1 binders'),
        (operators.replace('+% 1,', '+%1,'), 'expected a standalone infix operator'),
        (operators.replace('+% 1,', '1+%,'), 'expected a standalone infix operator'),
        (operators.replace('score combine=', 'score, combine='), 'expected a place or label name'),
    ]
    for text, error in cases:
        file = work / 'caller.vive'
        file.write_text(text)
        bad = subprocess.run([CORE / '.lake/build/bin/nativeC', 'export', file, 'caller', 'vive_caller'],
                             capture_output=True, text=True)
        assert bad.returncode and error in bad.stderr, bad.stderr


def check_inline_alternate(work):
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
    fn = export(work, source, [BYTE, c.c_size_t, WORD, WORD])
    data = (c.c_uint8 * 2)(3, 5)
    assert observe(fn, data, 1, 1, 1) == (11, 8, 1) and data[0] == 11
    assert observe(fn, data, 1, 1, 0) == (11, 7, 1) and data[0] == 7
    assert observe(fn, data, 1, 0, 1) == (11, 5, 1) and data[0] == 5
    assert observe(fn, data, 1, 0, 0) == (11, 4, 0) and list(data) == [5, 5]
    assert observe(fn, data, 2, 0, 0) == (11, 8, 1) and list(data) == [11, 26]


def check_fragment_inputs(work):
    (work / "pair.vive").write_text("""fragment Pair(T, score, saved:T, left:expr, word:word)
  ..body
  score = saved * 100 + left * 10 + word + left
""")
    source = """import pair.vive
places: word
private fn step edit n -> value
  n += 1
  guard n != 3
  return n

fn caller val n -> state result good
  on fail goto failed
  expand Pair(word, sum, u8(n), step(edit n)?, step(edit n)?)
    n += 1
  return n, sum, 1
  failed:
  return n, 0, 0
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 3) == (6, 349, 1)
    assert observe(fn, 1) == (3, 0, 0)
    assert observe(fn, 2) == (3, 0, 0)
    assert observe(fn, 256) == (256, 0, 0)
    check_framed(work)


def check_grouped_input(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_mixed_template_input(work):
    (work / "family.vive").write_text("""family Named name fields
  signature {name}Inputs fields
  fn name ..{name}Inputs =>

fragment Apply worker inputs
  return worker inputs?
""")
    source = """import family.vive
places: word

instantiate Named offset (base:word, delta:u8)
  base + word(delta)

fn shifted base =>
  expand Apply offset (base, u8(7))

fn caller x -> low high original
  first = shifted(x)?
  next = offset(first, u8(1))?
  return first next x
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 12) == (19, 20, 12)
    site = work / "invalid.vive"
    for original, broken, location in [
        ("(base:word, delta:u8)", "(base:word,, delta:u8)", "4:37"),
        ("(base:word, delta:u8)", "(base:word, delta:u8,)", "4:47"),
        ("(base, u8(7))", "(base, u8(7])", "8:30"),
    ]:
        site.write_text(source.replace(original, broken))
        bad = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", site, "caller", "vive_caller"],
                             capture_output=True, text=True)
        assert bad.returncode == 1 and f"{site}:{location}:" in bad.stderr, bad.stderr


def check_template_forwarding(work):
    source = """places: word
fragment Combine(score, scale, saved:word, left:expr, right:expr)
  ..body
  score = saved * scale + left * 10 + right + left
fragment Apply(worker, score, scale, saved:expr, left:expr, n)
  expand worker(score, .., step(..)?)
    ..body
private fn step edit n -> value
  n += 1
  guard n != 3
  return n

family Invoker(name, scale, worker, use)
  fn name val n -> state result good
    on fail goto failed
    use Apply(worker, sum, .., n, step(edit n)?, n)
      n += 1
    return n, sum, 1
    failed:
    return n, 0, 0

static for name scale in [(caller,100)]
  instantiate Invoker .. Combine expand
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 3) == (6, 349, 1)
    assert observe(fn, 1) == (3, 0, 0)
    assert observe(fn, 2) == (3, 0, 0)

    site = work / "broken.vive"
    site.write_text(source.replace("score, .., step", "score, .., .., step"))
    bad = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", site, "caller", "vive_caller"],
                         capture_output=True, text=True)
    assert bad.returncode == 1 and f"{site}:6:" in bad.stderr


def check_protected_forwarding(work):
    source = """places: word
fragment Plain left value
  left = value
fragment Protected right {value}
  right = {value}
fragment Echo v:expr
  seen = v
fragment Pair left right local {value}
  {value} := 17
  expand Plain ..
  expand Protected(..)
fn caller(value) -> first second third
  expand Pair(first, .., second)
  expand Echo value in 0 .. 5
  return first, second, seen
"""
    explicit = source.replace("expand Plain ..", "expand Plain left value").replace(
        "expand Protected(..)", "expand Protected(right, {value})")
    for i, text in enumerate((source, explicit)):
        path = work / str(i)
        path.mkdir()
        fn = export(path, text, [WORD])
        assert observe(fn, 3) == (3, 17, 1)
        assert observe(fn, 5) == (5, 17, 0)


def check_fragment_owners(work):
    source = """places: word
type Words = ref<owner>
private fn parcel(x) -> item:owner
  owner.from item x 3 ?
private fn total(src:Words) =>
  n = 0
  for value in src
    n +%= value
  return n
fragment Consume(item:expr, dst)
  using item
  dst = total(&item)?
fragment Forward(dst, block:expr)
  expand Consume(move block, dst)
fn caller(x) -> left right good
  pkg := parcel(x)?
  expand Forward(a, move pkg)
  expand Consume parcel(x + 1)? b
  return a, b, 1
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 70) == (73, 74, 1)
    check_framed(work)

    escaped = """places: word
struct Box value:word
fragment Lend(item:expr)
  return &item
private fn box(value) -> b:Box = .(value)
fn caller(source:&Box) -> ref:&Box@source
  expand Lend(box(source.value)?)
"""
    for text, diagnostic in [
        (source.replace("move pkg", "pkg"), "does not permit copying"),
        (source.replace("  expand Consume parcel", "  drop pkg\n  expand Consume parcel"), "not definitely live"),
        (escaped, "must derive from 'source'"),
    ]:
        file = work / "caller.vive"
        file.write_text(text)
        bad = subprocess.run([CORE / ".lake/build/bin/vive", "check", file], capture_output=True, text=True)
        assert bad.returncode == 1 and diagnostic in bad.stderr


def check_direct_fragments(work):
    (work / "provider.vive").write_text("""fragment step dst amount
  dst += 2 * amount
fragment Rows entries columns
  static for columns in entries
    ..body
fragment nested left right amount
  expand step left amount
  step right amount
""")
    source = """imports provider
places: word
fragment plus dst amount
  dst += amount
fragment set dst amount
  dst += 3 * amount
fragment Install dst
  if dst > 0
    let plus = fn(seed amount:word)
      dst = dst +% seed +% amount
    ..body
fragment Twice dst amount
  plus(dst, amount)
  expand plus dst amount
fragment Finish
  return result, left, right
private step dst amount
  guard amount != 0

fn caller val n -> final used good
  result := 0
  set result 1
  plus result n
  step result n ?
  expand step result n
  expand set result n
  static for item in [
    plus step
  ]
    result += 1
  left := 1
  right := 1
  nested(left, right, n)
  Install(left)
    plus right n
    Twice right n
  plus right n
  let Twice = fn(a b:word) /* This binding shadows
                              the earlier fragment. */
    result = result +% a +% b
  Twice(left, right)
  Rows [3 9, 4 1, 4 2] (key, increment)
    if key == n
      result += increment
  Finish()
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 4) == (58, 19, 9)


def check_fragment_bodies(work):
    (work / "mutate.vive").write_text("""fragment Update(xs, index, item) local x
  x := index
  slots.take xs x item ?
  ..body
  slots.put xs x item ?
fragment EditPair(xs, low, high) local {key}
  expand Seed [1 {key}]
  expand Update(xs, 0, low)
    expand Update(xs, {key}, high)
      ..body
fragment CopyRaw(dst) local {held}
  locals {held}:word
  set {held} 1
  set dst {held}
fragment Seed(pairs) local value, {slot}
  static expand (value, {slot}) in pairs
    {slot} := value
""")
    source = """import mutate.vive
places: word
fn caller(index) -> first second used
  let xs:slots<word>
  slots.init xs 2 ?
  on fail drop(xs)
  x, y = 10, 20
  slots.put xs 0 x ?
  slots.put xs 1 y ?
  EditPair xs x y
    x += index
    y += x
  n = xs.len
  slots.take xs 0 x ?
  slots.take xs 1 y ?
  drop(xs)
  return x, y, n
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 7) == (17, 37, 2)
    assert not fn(2**64 - 1, *(c.byref(WORD()) for _ in range(3)))
    for text, diagnostic in [
        (source.replace("x += index", "x += )"), "caller.vive:11:10:"),
        (source.replace("x += index\n    y += x", "/* empty */"), "expected an indented fragment body"),
        ("import mutate.vive\nproc get in out?:word ok = out err =\n"
         "  expand CopyRaw(out)\n  return ok\nend\n", "mutate.vive:12:1: S_SYNTAX: use a fragment"),
        ("fragment Copy() local {held}\n  {held} := 3;\n  return {held};\n"
         "proc get in out?:word ok = out err =\nsurface {\n  expand Copy()\n}\nend\n",
         "caller.vive:2:1: S_SYNTAX: use a fragment"),
        ("fragment Twice()\n  ..body\n  ..body\n", "only one ..body"),
    ]:
        file = work / "caller.vive"
        file.write_text(text)
        bad = subprocess.run([CORE / ".lake/build/bin/vive", "check", file], capture_output=True, text=True)
        assert bad.returncode == 1 and diagnostic in bad.stderr


def check_edit_defaults(work):
    source = """places: word
struct Counter count
signature edit: state:Counter step:word
signature Seed(value:word) -> step
signature: edit other:u32

private fn initial: Seed = value
private fn byte(edit) -> :word = word(edit)

fn advance ..state step
  count += step
  step += 1
private fn read_count state:Counter => state.count
private fn advance_from val step => step
private fn consume take state =>
  using state
  return state.count

fn caller n -> a b c
  state := Counter(n)
  step = initial(byte(3)?)?
  advance(edit state, edit step)?
  current = read_count(state)?
  last = advance_from(step)?
  return consume(move state)?, current, last
"""
    fn = export(work, source, [WORD])
    check_framed(work)
    assert observe(fn, 14) == (17, 17, 4)
    tool = CORE / ".lake/build/bin/surfaceCompiler"
    info = json.loads(subprocess.check_output([tool, "signature", work / "caller.vive", "--entry", "advance"]))
    signature = info["signatures"][0]
    assert signature["public"] and signature["calls"][0]["text"] == "advance(edit state, edit step)"
    for old, new, diagnostic in (
        ("advance(edit state", "advance(state", b"declares 'edit state:Counter'"),
        ("advance ..state step", "advance ..state step:word", b"requires an edit parameter"),
    ):
        file = work / "bad.vive"
        file.write_text(source.replace(old, new))
        bad = subprocess.run([CORE / ".lake/build/bin/vive", "check", file], capture_output=True)
        assert bad.returncode == 1 and diagnostic in bad.stderr, bad.stderr


def check_qualified_inputs(work):
    source = """places: word
signature Region src:view<word> i, edit dst:mutview<word>

private fn bump edit dst:mutview<word>, i, src:view<word> =>
  dst[i] += src[0]
  dst[i]

private fn current dst:mutview<word>, i => dst[i]

private fn pair ..a:Region ..b:Region =>
  let update = fn() -> n
    return bump(..a, i: 0)?
  before = update()?
  after = bump(..b)?
  before + after

fn caller ..left:Region ..right:Region -> total first second
  x = pair(..left, ..right)?
  y = current(..left, i: 0)?
  return x y, right.dst[right.i]
"""
    region = [OUT, c.c_size_t, WORD, OUT, c.c_size_t]
    fn = export(work, source, region * 2)
    check_framed(work)
    src = (WORD * 1)(4)
    left, right = (WORD * 1)(1), (WORD * 2)(2, 3)
    a = (src, 1, 9, left, 1)
    assert observe(fn, *a, src, 1, 1, right, 2) == (12, 5, 7)
    results = [WORD(99) for _ in range(3)]
    assert not fn(*a, src, 1, 2, right, 2, *(c.byref(v) for v in results))
    assert (left[0], list(right)) == (9, [2, 7])
    assert [v.value for v in results] == [99] * 3

    names = work / "names"
    names.mkdir()
    caller = export(names, """places: word
signature One c
signature Two b_c
signature Pair ..a_b:One ..a:Two
struct Names a_b a
fn caller ..Pair a_b_c -> x y z
  row := Names(..0, a_b: a_b.c, a: a.b_c)
  return row.a_b row.a a_b_c
""", [WORD] * 3)
    check_framed(names)
    assert observe(caller, 7, 8, 9) == (7, 8, 9)

    anchored = """places: word
private record Position anchored bytes read index:word
private record Pair paired x y x:Position y:Position
signature Row data:bytes spot:Position@data
private fn place_at data:bytes i -> spot:Position@data
  at = i
  pack spot at
private fn compare ..a:Row ..b:Row -> choice:Position@a.data
  let pick = fn(..a:Row) -> selected:Position@a.data
    index = if a.data[a.spot.index] < b.data[b.spot.index] then a.spot.index else 0
    pack selected index
  return pick(..a)?
private fn pair ..a:Row ..b:Row -> both:Pair@a.data&b.data
  let merge = fn(..a:Row) -> selected:Pair@a.data&b.data
    using on fail pa := place_at(a.data a.spot.index)?
    pb := place_at(b.data b.spot.index)?
    pack selected pa pb
  return merge(..a)?
fn caller src:bytes peer:bytes -> x y z
  using here := place_at(src 1)?
  using there := place_at(peer 0)?
  using p := compare(src here peer there)?
  using both := pair(src here peer there)?
  return src[p.index], peer[both.y.index], both.x.index
"""
    scoped = work / "scoped"
    scoped.mkdir()
    run = export(scoped, anchored, [BYTE, c.c_size_t] * 2)
    lhs, rhs = (c.c_uint8 * 2)(0, 3), (c.c_uint8 * 1)(7)
    assert observe(run, lhs, 2, rhs, 1) == (3, 7, 1)
    check_framed(scoped)
    info, = json.loads(subprocess.check_output([CORE / ".lake/build/bin/surfaceCompiler",
            "signature", scoped / "caller.vive", "--entry", "compare"]))["signatures"]
    assert info["parameters"][-1] == {"name": "b.spot", "mode": "read", "type": "Position@b.data"}
    assert info["success"][0]["type"] == "Position@a.data"
    assert info["calls"][0]["text"] == "choice = compare(..a, ..b)"

    borrowed = """type View = bytes
signature Input data:View
private fn partial ..row:Input -> left right:View
  left = row.data[0,1]
  using on fail left
  right = row.data[1,2]
fn caller src:bytes -> x y z:word
  a, b := partial(src)?
  return a[0], b[0], b[1]
"""
    loans = work / "loans"
    loans.mkdir()
    fn = export(loans, borrowed, [BYTE, c.c_size_t])
    check_framed(loans)
    assert observe(fn, (c.c_uint8 * 3)(4, 5, 6), 3) == (4, 5, 6)
    loan, = json.loads(subprocess.check_output([CORE / ".lake/build/bin/surfaceCompiler",
            "signature", loans / "caller.vive", "--entry", "partial"]))["signatures"]
    assert [r["type"] for r in loan["success"]] == ["View@row.data"] * 2

    bad = work / "bad.vive"
    for text, why in [
        (source.replace("pair(..left, ..right)", "pair(..left, ..left)"), b"duplicate slot in call"),
        (source.replace("  x = pair", "  left = 0\n  x = pair"), b"select or forward"),
        (source.replace("caller ..left:Region", "caller left ..left:Region"), b"duplicate input name"),
        (source.replace("caller ..left:Region", "caller ..left:Region left"), b"duplicate input name"),
        (borrowed.replace("data:View", "data other:View").replace("partial(src)", "partial(src, src)"),
         b"needs an explicit origin"),
        (anchored.replace("src here peer there", "src there peer here"), b"different view"),
        (anchored.replace("selected:Position@a.data", "selected:Position@b.data"), b"different view"),
    ]:
        bad.write_text(text)
        r = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", bad, "caller", "vive_bad"],
                           capture_output=True)
        assert r.returncode == 1 and why in r.stderr, r.stderr


def check_typed_result(work):
    source = """places: word
struct Plan count
signature Make(Plan): Plan ! reason:word
private make: Make
  if !Plan fail 27
  .(Plan)
private empty() -> Plan = .(0)
private named(value) -> Plan:word = value
fn caller n -> count echoed err
  if try make(n, plan, reason)
    return plan.count, named(n)?, 0
  zero := empty()?
  return zero.count, 0, reason
"""
    fn = export(work, source, [WORD])
    check_framed(work)
    assert observe(fn, 8) == (8, 8, 0)
    assert observe(fn, 0) == (0, 0, 27)
    original = work / "original.vive"
    original.write_text(source.replace("): Plan", ") -> :Plan")
                        .replace("empty() -> Plan", "empty(): Plan")
                        .replace("named(value) -> Plan:word", "named(value, ?Plan) -> Plan"))
    unit = subprocess.check_output([CORE / ".lake/build/bin/nativeC", "export", original, "caller", "vive_caller"])
    assert unit == (work / "caller.c").read_bytes()


def check_anonymous_results(work):
    source = """places: u32
signature Input result
signature Classify ..Input -> word ! code:word
private fn keep ..Input => result
private fn echo result =>
  return keep(..)?
private fn classify: Classify
  if !result fail 27
  return word(result)
fn caller n -> a b c:word
  result := echo(n)?
  if try classify(.., answer, reason)
    return word(result), answer, 1
  return word(result), reason, 0
"""
    fn = export(work, source, [c.c_uint32])
    check_framed(work)
    assert observe(fn, 0) == (0, 27, 0)
    assert observe(fn, 0xffffffff) == (0xffffffff, 0xffffffff, 1)
    tool = CORE / ".lake/build/bin/surfaceCompiler"
    info = json.loads(subprocess.check_output([tool, "signature", work / "caller.vive", "--entry", "keep"]))
    example = info["signatures"][0]["calls"][0]["text"]
    assert example == "result_ = keep(result)", example
    bad = work / "bad.vive"
    for old, new, diagnostic in (
        (".., answer, reason", ".., reason", b"anonymous result positionally"),
        (".., answer, reason", ".., answer: answer, reason", b"anonymous result positionally"),
        ("signature Input result", "signature Input result => result", b"signature cannot have a body"),
        ("keep ..Input", "keep: Input", b"use '=' for the body of a named signature"),
    ):
        bad.write_text(source.replace(old, new))
        check = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True)
        assert check.returncode == 1 and diagnostic in check.stderr, check.stderr


def check_column_predicates(work):
    source = Path(__file__).with_name("column_predicates.vive").read_text()
    fn = export(work, source, [OUT, c.c_size_t, WORD, WORD, WORD, WORD])
    check_framed(work)
    data = (WORD * 1)(9)
    assert observe(fn, data, 1, 3, 0, 9, 0) == (1, 1, 0)
    assert observe(fn, data, 1, 3, 0, 0, 1) == (0, 1, 1)
    assert observe(fn, data, 1, 3, 9, 9, 1) == (0, 0, 0)
    assert observe(fn, data, 1, 0, 9, 9, 1) == (1, 1, 0)


def check_column_methods(work):
    source = Path(__file__).with_name("column_methods.vive").read_text()
    fn = export(work, source, [WORD, WORD, WORD])
    check_framed(work)
    largest = 2**64 - 1
    assert observe(fn, 4, 5, 4) == (7, 5, 6)
    assert observe(fn, 4, 3, 4) == (2, 5, 4)
    assert observe(fn, 0, largest, 1) == (7, 1, largest)
    assert observe(fn, 4, largest, 5) == (99, 5, largest)
    invalid = work / "bad.vive"
    invalid.write_text("fn bad(x:word, y:word) -> :word\n  all [x y] == x + 1\n")
    bad = subprocess.run([CORE / ".lake/build/bin/vive", "check", invalid], capture_output=True)
    assert bad.returncode == 1 and b":2:18: S_SYNTAX: parenthesize a complete predicate list" in bad.stderr


def check_terminal_results(work):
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
    fn = export(work, source, [BYTE, c.c_size_t, WORD])
    check_framed(work)
    data = (c.c_uint8 * 5)(1, 2, 3, 4, 5)
    assert observe(fn, data, len(data), 1) == (1027, 1, 1)
    assert observe(fn, data, len(data), 2) == (0, 0, 0)
    assert observe(fn, data, 0, 0) == (0, 0, 0)
    data[3] = 255
    assert observe(fn, data, len(data), 1) == (2000, 1, 1)
    for ty in ("f32", "f64"):
        (work / "caller.vive").write_text(f"fn caller x y:{ty} -> :{ty}\n  (x + y)\n")
        check_framed(work)
    entry = "fn missing data:bytes<u16le> pos =>\n"
    for body in ("  item(data pos answer)?", "  invoke item data pos answer ?", "  if pos\n    data[pos]"):
        file = work / "bad.vive"
        file.write_text(source + entry + body + "\n")
        bad = subprocess.run([CORE / ".lake/build/bin/vive", "check", file], capture_output=True)
        assert bad.returncode == 1, body


def check_ordered_value(work):
    source = Path(__file__).with_name("ordered_value.vive").read_text()
    fn = export(work, source, [WORD, WORD])
    check_framed(work)
    assert observe(fn, 1, 99) == (33, 2, 1)
    assert observe(fn, 0, 7) == (22, 3, 1)
    assert observe(fn, 0, 0) == (11, 3, 1)
    assert observe(fn, 99, 7) == (0, 1, 0)
    assert observe(fn, 3, 7) == (0, 2, 0)
    invalid = work / "bad.vive"
    for body, location, message in [
        ("  => 7\n  5", "2:3", "expected a predicate"),
        ("  x =>\n  5", "2:5", "expected a selected value"),
        ("  x => 7", "2:5", "expected a final fallback value"),
        ("  for i in ..x\n    i == 3 =>\n  0", "3:12", "expected a selected value"),
    ]:
        invalid.write_text("fn bad(x:word) -> :word\n" + body + "\n")
        bad = subprocess.run([CORE / ".lake/build/bin/vive", "check", invalid], capture_output=True)
        assert bad.returncode == 1 and f":{location}: S_SYNTAX: {message}".encode() in bad.stderr


def check_ordered_assignment(work):
    source = Path(__file__).with_name("ordered_assignment.vive").read_text()
    update = export(work, source, [WORD])
    check_framed(work)
    assert observe(update, 0) == (17, 3, 1)
    assert observe(update, 1) == (17, 5, 0)
    assert observe(update, 4) == (13, 3, 1)
    assert observe(update, 7) == (99, 5, 1)
    assert observe(update, 8) == (17, 7, 0)
    assert observe(update, 16) == (81, 3, 1)
    assert observe(update, 24) == (115, 7, 1)


def check_indexed_assignment(work):
    index = export(work, """places: word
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
    check_framed(work)
    assert observe(index, 1, 0) == (5, 1, 9)
    assert observe(index, 1, 1) == (5, 0, 9)
    assert observe(index, 0, 1) == (23, 1, 9)

    assert observe(index, 0, 2) == (24, 1, 9)
    assert observe(index, 0, 3) == (7, 1, 9)
    assert observe(index, 1, 3) == (5, 0, 9)


def check_braced_assignment(work):
    pair = export(work, """frame module writes;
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
    check_framed(work)
    assert observe(pair, 0) == (9, 7, 9)
    assert observe(pair, 1) == (1, 2, 1)
    assert observe(pair, 2) == (9, 7, 6)
    assert observe(pair, 3) == (9, 7, 10)

    invalid = work / "bad.vive"
    for body, message in [
        ("    i => 7", "not definitely live"),
        ("    i =>", "expected a selected value"),
        ("    _ => 8\n    i => 7", "expected the fallback to be last"),
    ]:
        invalid.write_text(f"fn get(i:word) -> out:word\n  value =\n{body}\n  out = value\n")
        bad = subprocess.run([CORE / ".lake/build/bin/vive", "check", invalid], capture_output=True)
        assert bad.returncode == 1 and message.encode() in bad.stderr, bad.stderr


def check_early_rules(work):
    fn = export(work, """places: word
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
    check_framed(work)
    assert observe(fn, 12, 77) == (2, 8, 9)
    assert observe(fn, 6, 4) == (4, 6, 0)
    assert observe(fn, 3, 2) == (3, 3, 1)


def check_rule_fallback_names(work):
    fn = export(work, """places: word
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
    check_framed(work)
    assert observe(fn, 1, 5) == (7, 9, 1)
    assert observe(fn, 0, 5) == (5, 5, 0)


def check_braced_rules(work):
    fn = export(work, """frame module rules;
fn caller(x:word, y:word) -> a:word, b:word, flag:word=0 {
  if x { y => x, y, 1; }
  return y, x;
}
""", [WORD, WORD])
    check_framed(work)
    assert observe(fn, 3, 5) == (3, 5, 1)
    assert observe(fn, 0, 5) == (5, 0, 0)


def check_result_lifetimes(work):
    fn = export(work, """places: word
record Item value:word
type Result = Item
private fn fetch(x) -> item:Item ! item
  item = Item(x +% 1)
  guard x != 0
fn caller(x) -> a b c
  on fail goto failed
  let value:Result = fetch(x)?
  a = value.value
  seen = 0
  again:
  drop value
  value = fetch(x -% seen)?
  seen = seen +% 1
  if seen < 3 goto again
  b = value.value
  drop value
  return a, b, 1
  failed:
  a = value.value
  drop value
  return a, 0, 0
""", [WORD])
    assert observe(fn, 0) == (1, 0, 0)
    assert observe(fn, 1) == (1, 0, 0)
    assert observe(fn, 7) == (8, 6, 1)


def check_tested_operands(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_positional_groups(work):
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
    fn = export(work, source, [WORD] * 3)
    assert observe(fn, 2, 7, 0) == (1, 5, 5)
    assert observe(fn, 7, 2, 9) == (0, 0, 9)
    check_framed(work)

    path = work / "one.vive"
    path.write_text(source.replace("ordered x y\n  guard x < y", "ordered x\n  guard x"))
    result = subprocess.run([CORE / ".lake/build/bin/vive", "check", path], capture_output=True, text=True)
    assert result.returncode == 1 and "'ordered' expects 1 arguments" in result.stderr


def check_range_groups(work):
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
  return first second, digits(row.a ..)? + digits(..view .. c: c)?
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 1) == (134, 349, 200)
    assert observe(fn, 0) == (103, 239, 242)
    check_framed(work)


def check_refusal_branch(work):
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
    fn = export(work, source, [WORD])
    assert observe(fn, 0) == (13, 7, 64)
    assert observe(fn, 2) == (13, 2, 25)
    check_framed(work)


def check_variant_retry(work):
    fn = export(work, """places: word
private variant Parcel = Empty | Loaded payload:owner attempts:word
private record Delivery zone:word parcel:Parcel

private fn retire(take box:Delivery) ! box
  with move box
    with move box.parcel as Empty()?
      return

private fn deliver(edit box:Delivery)
  with edit box.parcel as Loaded(..)?
    attempts += 1
    guard attempts == 2

fn caller(x) -> value count zone
  let data:owner
  owner.from data x ?
  box := Delivery(7, Loaded(move data, 0))
  if try invoke retire(box)
    fail
  on fail drop(box)
  if try invoke deliver(box)
    drop(box)
    fail
  deliver(edit box)?
  with move box
    with move box.parcel as Loaded(item, n)?
      owner.load value item 0 ?
      drop(item)
      return value, n, box.zone
""", [WORD])
    assert observe(fn, 41) == (41, 2, 7)


def check_constructor_ranges(work):
    source = """struct Sample<T>
  tag:word
  low high:T
  scale:u8

fn caller(low high:word) -> a b c:word
  let row:Sample<word> = Sample(17, .., 2)
  let base:Sample<word> = Sample(..3)
  return row.low, row.high, row.tag + word(row.scale) * word(base.scale) + base.high
"""
    fn = export(work, source, [WORD, WORD])
    assert observe(fn, 41, 73) == (41, 73, 26)
    # The repeated literal must fit the last field even when it fits the others.
    bad = work / "bad.vive"
    bad.write_text(source.replace("..3", "..256"))
    check = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True)
    assert check.returncode == 1 and b"outside u8" in check.stderr

    # A C layout alone does not grant permission to copy a nested field.
    bad.write_text("record Key repr C id:word\nstruct Pair first last:Key\n")
    check = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True)
    assert check.returncode == 1 and b"cannot derive" in check.stderr


def check_imported_field_defaults(work):
    (work / "bounds.vive").write_text("""places: u16
signature: start first:u8
struct Bounds start stop
struct Sample
  tag:u8 first last
  count:u32
""")
    fn = export(work, """imports bounds
places: word
fn caller(value) -> a b c
  pair := Bounds(value, 7)?
  row := Sample(9, pair.start, pair.stop, count: 65536)
  return word(row.first) + word(row.count), sizeof<Bounds>(), sizeof<Sample>()
""", [WORD])
    assert observe(fn, 511) == (66047, 4, 12)
    check_framed(work)


def check_field_initializers(work):
    (work / "width.vive").write_text("private record Width open in caller.vive x y:u8=7 derive copy forget\n")
    fn = export(work, """imports width
defaults word wrapping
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
    check_framed(work)

    bad = work / "bad.vive"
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
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True, text=True)
        assert result.returncode and reason in result.stderr, result.stderr


def check_contextual_constructor(work):
    source = """struct Pair high low:word
struct Box<T> pair:T tag:u8
private fn make(high low:word) -> box:Box<Pair> = .(.(..), 7)
private fn score(box:Box<Pair>) -> value:word = 10 * box.pair.high + box.pair.low
fn caller(high low:word) -> a b c:word
  box := make(..)?
  box.pair = .(low, high)
  return score(.(.(..), 3))?, box.pair.high, word(box.tag)
"""
    fn = export(work, source, [WORD, WORD])
    assert observe(fn, 9, 4) == (94, 4, 7)
    check_framed(work)

    bad = work / "bad.vive"
    bad.write_text(source.replace("box := make(..)?", "box := .(.(..), 7)"))
    check = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True)
    assert check.returncode == 1 and b"needs an expected record type" in check.stderr


def check_static_table(work):
    fn = export(work, """places: word
private replace edit data:mutbytes
  data[0] = 23
fn caller start index -> first last size
  on fail return ..0
  let initial:u8[6] = .(2 3 5 7 11 13)
  let box:cell<u8[6]>
  cell.new box initial ?
  using box
  replace(edit box[start..])?
  let sources:bytes[] = [box]
  data := sources[0]
  let rows:bytes[] = [static for i in [1 3 0] => data[start + i,2]]
  row := rows[index]
  return row[0], row[1], row.len
""", [WORD, WORD])
    assert observe(fn, 0, 0) == (3, 5, 2)
    assert observe(fn, 1, 1) == (11, 13, 2)
    assert observe(fn, 0, 2) == (23, 3, 2)
    assert observe(fn, 0, 3) == (0, 0, 0)
    # Row zero fits, but constructing the next window refuses.
    assert observe(fn, 2, 0) == (0, 0, 0)


def check_static_elements(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_array_constructor(work):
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
    fn = export(work, source, [WORD, WORD])
    assert observe(fn, 3, 5) == (2, 3, 5)
    assert observe(fn, 65536, 5) == (1, 7, 9)
    assert observe(fn, 3, 65536) == (2, 7, 9)
    check_framed(work)

    bad = work / "bad.vive"
    for initializer in ("[7]", "[7 9 0]", ".(7 ..)", "[static for i in ..3 => i]"):
        bad.write_text(source.replace("[7 9]", initializer))
        check = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True)
        assert check.returncode == 1 and b"requires 2 positional elements" in check.stderr


def check_owned_array(work):
    (work / "bins.vive").write_text("""places: word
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
    fn = export(work, """imports bins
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
    check_framed(work)


def check_checked_constructor(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_constructor_replacement(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_variant_payload(work):
    fn = export(work, """variant Token = End | Letter byte:u8 rest:word derive copy forget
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
    check_framed(work)


def check_checked_constructor_move(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_unit_update(work):
    fn = export(work, """defaults word wrapping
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
    check_framed(work)


def check_checked_update(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_indexed_methods(work):
    fn = export(work, """struct Cell value:word

fn advance(edit i:word) -> old:word
  old = i
  i +%= 1

fn Cell_value(c:&Cell) -> n:word = c.value + 10
fn write(edit c:Cell, n:word)
  c.value = n

fn caller(start:word) -> left right end:word
  let cells:Cell[2] = ..0
  i = start
  other = start ^ 1
  edit.call write cells other 20 ?
  cells[advance(edit i)?].write(advance(edit i)?)?
  return cells[0].value()?, cells[1].value, i

""", [WORD])
    assert observe(fn, 0) == (11, 20, 2)
    assert observe(fn, 1) == (30, 2, 3)
    check_framed(work)


def check_tested_method(work):
    fn = export(work, """struct Inbox capacity attempts:word
struct Lane inbox:Inbox
namespace messages for Inbox
fn receive(edit inbox:Inbox, take msg:buffer<u8>) -> first:word ! msg
  inbox.attempts += 1
  guard msg.len <= inbox.capacity
  first = word(msg[0])
  drop(msg)

namespace
fn caller(index:word) -> attempts accepted value:word
  let lanes:Lane[2] = ..0
  lanes[0].inbox.capacity = 1
  let msg:buffer<u8>
  one := 1
  seed := u8(37)
  buffer.repeat msg one seed ?
  if !try lanes[index].inbox.receive(move msg, first)
    using msg
      return lanes[1].inbox.attempts, 0, word(msg[0])
  return lanes[0].inbox.attempts, 1, first
""", [WORD])
    assert observe(fn, 0) == (1, 1, 37)
    assert observe(fn, 1) == (1, 0, 37)
    assert observe(fn, 2) == (0, 0, 37)
    check_framed(work)


def check_resident_windows(work):
    fn = export(work, """places: word

private fn step(edit i, mode) =>
  i += 1
  guard mode != 1
  return mode

private fn mark(prefix:bytes, edit suffix:mutbytes, mode)
  suffix[0] = prefix[0]
  guard mode != 2

private fn stamp(value, edit suffix:mutbytes)
  suffix[0] = value

fn caller(index cut mode) -> result low high
  let rows:array<array<u8,4>,2> = ..0
  rows[0][0] = 11
  rows[1][0] = 22
  i = index
  on fail goto finish
  if mode == 4
    invoke stamp(i, edit rows[i][step(edit i, cut)?..]) ?
  else if mode == 5
    stamp(i, edit rows[i][step(edit i, cut)?..])?
  else if mode == 3
    invoke mark rows[i][..cut] rows[i][cut..] mode ?
  else
    mark(rows[i][..cut], edit rows[i][cut..], step(edit i, mode)?)?
  i += 10
  finish:
  return i, word(rows[0][2]), word(rows[1][2])
""", [WORD, WORD, WORD])
    assert observe(fn, 0, 2, 0) == (11, 11, 0)
    assert observe(fn, 1, 2, 1) == (2, 0, 0)
    assert observe(fn, 1, 2, 2) == (2, 0, 22)
    assert observe(fn, 1, 2, 3) == (11, 0, 22)
    # Both select row 1. Only the logical call snapshots i before the cut.
    assert observe(fn, 1, 2, 4) == (12, 0, 2)
    assert observe(fn, 1, 2, 5) == (12, 0, 1)
    assert observe(fn, 0, 5, 0) == (0, 0, 0)
    check_framed(work)


def check_signed_coordinates(work):
    for policy in ("checked", "wrapping"):
        dst = work / policy
        dst.mkdir()
        fn = export(dst, f"""places: word
arithmetic {policy}
struct Row value:word
private fn pick(edit count, index:i8) -> selected:i8
  count += 1
  return index
private fn combine(cell:&Row, other) => cell.value + other
fn caller(i:i8) -> accepted value visits
  let cells:Row[129] = ..0
  visits = 0
  on fail return 0 0 visits
  cells[pick(edit visits, i)? + 1].value = 7
  item = cells[i + 1].value
  value = combine(&cells[i + 1], item)?
  accepted = 1
""", [c.c_int8])
        for i in range(-128, 128):
            assert observe(fn, i) == ((1, 14, 1) if -1 <= i < 127 else (0, 0, 1))
        check_framed(dst)


def check_computed_places(work):
    fn = export(work, """defaults word wrapping
type LE16 = bytes<u16le>
struct Cursor index

private fn next(edit i) -> prior
  prior = i
  i++

fn caller(edit row:mutbytes, start) -> pos before after
  cursor := Cursor(start)
  place i = cursor.index, first = row[i], aligned = row.LE16[next(edit i)? + 1], second = row[i]
  place odd = row.u16le[2 * i - 1], unused = row.u64le[i + 100]
  snapshot = i
  i++
  first = 21
  second = 42
  aligned = 0x1234
  prior = odd
  odd = 0xabcd
  return snapshot prior aligned
""", [BYTE, c.c_size_t, WORD])
    for i in range(1, 4):
        row = (c.c_uint8 * (2 * i + 4))()
        assert observe(fn, row, len(row), i) == (i + 1, 0x3400, 0x12ab)
        assert bytes(row) == bytes(i) + bytes([21, 42]) + bytes(i - 1) + b"\xcd\xab\x12"
    check_framed(work)


def check_indexed_places(work):
    fn = export(work, """struct Cell low high extra:word
private fn advance(edit low high:word, amount:word)
  low += amount
  high += 1

private fn mark(edit cell:Cell)
  cell.low = 12

fn caller(start:word) -> sum left right:word
  let cells:Cell[2] = ..0
  i = start
  place pending = cells[i], unused = cells[100]
  place cells[i](low high)
  extra = 2
  i = start ^ 1
  high = extra
  if i < 2
    let cells:Cell[2] = ..0
    let i:word = 9
    place current = pending, current(low high)
    low = 7
  for lane in ..2
    place ..cells[lane]
    for step in ..2
      advance(edit low high, lane + step)?
  let old:Cell[2]
  move cells old
  cells = ..0
  pending.mark()?
  if try invoke advance(.., amount: 1)
    return old[start].low + old[start].high, cells[0].low, cells[1].low
  fail
""", [WORD])
    assert observe(fn, 0) == (12, 13, 0)
    assert observe(fn, 1) == (14, 0, 13)
    check_framed(work)


def check_nested_cursor(work):
    fn = export(work, """places: word
private step edit pos, col =>
  pos += 1
  return col

private read_first row:word[] => row[0]
private pick rows:slots<buffer<word>> edit pos, col =>
  if col >= 2 return read_first(&rows[step(edit pos, col - 2)?])?
  return rows[pos][step(..)?]

fn caller start col -> ok pos value
  using rows:slots<buffer<word>> = ..0
  slots.reserve rows 2 ?
  v = 81
  let data:buffer<word> = ..0
  using on fail data
    buffer.reserve data 1 ?
    buffer.put data v ?
    slots.put rows 0 data ?
  pos = start
  if try pick(rows pos col found)
    return 1 pos found
  return 0 pos 0
""", [WORD, WORD])
    assert observe(fn, 0, 0) == (1, 1, 81)
    # An inner refusal keeps the edit. A vacant outer slot skips it.
    assert observe(fn, 0, 1) == (0, 1, 0)
    assert observe(fn, 1, 0) == (0, 1, 0)
    # A marked buffer argument evaluates the supplied index once.
    assert observe(fn, 0, 2) == (1, 1, 81)
    assert observe(fn, 0, 3) == (0, 1, 0)
    check_framed(work)


def check_captured_window(work):
    fn = export(work, """record Row repr C values:word[2] derive copy forget
type Writable<T> = mutview<T>
private fn change rows:Writable<Row>, i:word -> :word
  rows[0].values[1] = 17
  return i

fn caller data:mutbytes i:word -> old now:word
  let rows:Writable<Row>
  view.open rows data 0 1 ?
  let select = fn() -> value:word
    return change(rows, i)?
  return rows[0].values[select()?], rows[0].values[1]
""", [BYTE, c.c_size_t, WORD])
    row = (WORD * 2)(0, 42)
    assert observe(fn, c.cast(row, BYTE), c.sizeof(row), 1)[:2] == (42, 17)
    check_framed(work)


def check_indexed_header(work):
    fn = export(work, """places: word
struct Cell low high:word
signature edit: cells[which](low):Cell[2]
signature Chosen cells edit which:word
fn step ..Chosen
  which ^= 1
  low = 9

private fn read cells[j].high:Cell[2], j:word => high

fn caller start -> left right seen
  let cells:Cell[2] = ..0
  cells[1].high = 42
  which = start
  if try step(..)
    return cells[0].low, cells[1].low, read(cells, which)?
  return which, cells[0].low, cells[1].low
""", [WORD])
    assert observe(fn, 0) == (9, 0, 42)
    assert observe(fn, 1) == (0, 9, 0)
    # The refusal at the write keeps the edit that preceded it.
    assert observe(fn, 3) == (2, 0, 0)
    check_framed(work)


def check_indexed_octets(work):
    fn = export(work, """places: word
type LE16 = bytes<u16le>
struct Initial LE16:u32[1]
struct Row data:u8[6] calls:word
type Holder = cell<Row>
signature edit: ..box:Holder

private next box =>
  before = calls
  box.calls += 1
  data[0] = 7
  return before

private change box saved =>
  data[2] = 0
  return saved

private apply box offset
  saved = data.LE16[next(..)?]
  data.LE16[next(..)?] += change(..)?
  data.u16be[offset] = data.LE16[1]

private pack_count(edit value:word) =>
  value = value << 16
  value

fn caller offset -> success value visits
  let row:Row = ..0
  let init:Initial[1] = ..0
  init[0].LE16[0] = 0x04030201
  row.data.u32le[0] = init[0].LE16[0]
  let box:Holder
  cell.new box row ?
  using box
  ok = 0
  if try apply(edit box, offset) then ok = 1
  snapshot = box.data.u32le[0]
  packed = box.calls.pack_count()? | box[0].data.u16be[4]
  return ok snapshot packed
""", [WORD])
    assert observe(fn, 4) == (1, 0x06040207, 0x20604)
    assert observe(fn, 5) == (0, 0x06040207, 0x20000)
    check_framed(work)


def check_byte_positions(work):
    fn = export(work, """places: word
type Half = bytes<u16be>
private next edit n =>
  before = n
  n += 1
  return before
private combine a b => a + b
private read row:Half => combine(row[@1] row[1])?

fn caller(edit data:mutbytes, pos) -> ok visits value
  i := 0
  on fail return 0, i, 0
  data.Half[@pos + next(edit i)?] += next(edit i)?
  return 1, i, read(data.Half)?
""", [BYTE, c.c_size_t, WORD])
    data = (c.c_uint8 * 5)(1, 2, 3, 4, 5)
    assert observe(fn, data, 5, 4) == (0, 1, 0)
    assert observe(fn, data, 5, 1) == (1, 2, 0x0204 + 0x0404)
    assert bytes(data) == bytes([1, 2, 4, 4, 5])
    check_framed(work)


def check_slot_header(work):
    fn = export(work, """places: word
struct Cell value:word
type Cells = slots<Cell>
private fn read_slot edit cells[i].value:Cells, i mode:word =>
  if !mode return 19
  if mode == 2
    slots.reserve cells 1 ?
    item := Cell(40)
    slots.put cells i item ?
  value

fn caller mode -> present found used
  using cells:Cells = ..0
  if try read_slot cells 0 mode v return 1, v, mode
  return 0, 0, mode
""", [WORD])
    assert observe(fn, 0) == (1, 19, 0)
    assert observe(fn, 1) == (0, 0, 1)
    assert observe(fn, 2) == (1, 40, 2)
    check_framed(work)


def check_indexed_edit(work):
    fn = export(work, """defaults word wrapping
struct Pair points
mobile record Cache rows:slots<Pair> edits:word
fragment Bonus rows local {row}
  edit rows[0] as {row}_0?
    {row}_0.points += row_0

fn caller mode -> total edits_seen last
  using cache:Cache = ..0
  place ..cache
  slots.reserve rows 2 ?
  item := Pair(4)
  slots.put rows 0 item ?
  index = if mode then 0 else 1
  edit cache.rows[index] as row(points) -> score else refused
    index += 1
    let charge = fn()
      cache.edits = edits + 1
    charge()?
    points += mode
    guard mode == 2
    return points + index
  row_0 := 2
  expand Bonus cache.rows
  return rows[0].points, edits, score
  refused:
  return rows[0].points, edits, index
""", [WORD])
    assert observe(fn, 0) == (4, 0, 1)
    assert observe(fn, 1) == (5, 1, 1)
    assert observe(fn, 2) == (8, 1, 7)
    check_framed(work)


def check_projected_capture(work):
    fn = export(work, """mobile record Holder values:word[2]
fn caller(start:word) -> result:word
  using box := Holder(..0)
  place box(values), selected = values[start]
  out = 0
  with edit box as ..
    let read = fn(i:word) -> n:word
      return selected + i
    let change = fn()
      selected += 1
    values[start] = 9
    change()?
    out = read(1)?
  return out
""", [WORD])
    assert observe(fn, 1)[0] == 11
    check_framed(work)


def check_projected_ranges(work):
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
  total := price(..packet ..)?
  return span.low, span.high, total + word(span.scale)
"""
    fn = export(work, source, [WORD, WORD])
    check_framed(work)
    assert observe(fn, 3, 2) == (3, 2, 82)
    bad = work / "bad.vive"
    for example, why in [
        (source.replace("1, ..bounds", "1, ..packet"), b"has no field 'low'"),
        (source.replace("price(..packet ..)", "price(..packet .., base: advance(..bounds, 1)?)"),
         b"overlaps a live loan"),
        (source.replace("price(..packet ..)", "price(..packet .., ..bounds)"), b"expected one forwarded"),
        (source.replace("price(..bounds:&Pair", "price(take ..bounds:Pair"), b"Pass 'move"),
        (source.replace("  base := advance(..packet.bounds", "  held := &packet.bounds\n  base := advance(..held"),
         b"may write back"),
    ]:
        bad.write_text(example)
        check = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", bad, "caller", "vive_caller"],
                               capture_output=True)
        assert check.returncode == 1 and why in check.stderr


def check_named_range_inputs(work):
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
    fn = export(work, source, [WORD, WORD, BYTE, c.c_size_t])
    check_framed(work)
    log = (c.c_uint8 * 2)()
    # The left input is read before advance. The right input sees its edit.
    assert observe(fn, 3, 4, log, 2) == (365, 124, 189)
    assert log[0] == 3
    for stop in (1, 2, 3):
        log[0], log[1] = 0, stop
        values = [WORD(9) for _ in range(3)]
        assert not fn(3, 4, log, 2, *(c.byref(v) for v in values))
        assert log[0] == stop and all(v.value == 9 for v in values)
    bad = work / "bad.vive"
    for operand, diagnostic in [
        ("tag: 1", b"outside the forwarded range"),
        ("tail: 1", b"outside the forwarded range"),
        ("middle: 1, middle: 2", b"unique names"),
        ("after: 1, middle: 2", b"declaration order"),
        ("0, middle: 1", b"immediately follow"),
        ("middle: Pair_advance(pair)?", b"edit"),
        ("middle: tick(..0)?", b"edit"),
        ("middle: pair.score(..256, 5)?", b"outside u8"),
    ]:
        bad.write_text(source.replace("middle: pair.advance()?", operand))
        check = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True)
        assert check.returncode == 1 and diagnostic in check.stderr, check.stderr


def check_fresh_range_inputs(work):
    fn = export(work, """record Pair left:word right:word derive copy forget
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
    check_framed(work)
    assert observe(fn, 1) == (0, 0, 7)
    values = [WORD(9) for _ in range(3)]
    assert not fn(0, *(c.byref(v) for v in values))
    assert all(v.value == 9 for v in values)


def check_forwarded_scope(work):
    # A nested function can need a hidden capture when its argument shadows the root.
    source = """places: word
private fn change(edit _frame0)
  _frame0 = 5
fn caller(val x) -> v
  place original = x
  let read = fn(x) -> n
    change(..)?
    return original + x
  return read(2)?
"""
    path = work / "scope.vive"
    for call in ["change(..)", "invoke change(..)", "invoke change(_frame 0)"]:
        path.write_text(source.replace("change(..)", call))
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", path], capture_output=True)
        diagnostic = b"no visible place" if ".." in call else b"'change' expects 1 arguments"
        assert result.returncode == 1 and diagnostic in result.stderr, result.stderr
    vacant = source.replace("change(edit _frame0)", "change() -> _frame0")
    path.write_text(vacant.replace("change(..)", "invoke change(..)"))
    result = subprocess.check_output([CORE / ".lake/build/bin/vive", "run", path, "caller", "3"])
    assert json.loads(result) == {"status": "ok", "result": 5}

    # Opening an implicit field must leave a previously allocated local alone.
    path = work / "caller.vive"
    path.write_text("""places: word
record Item _frame0 __vive_0:word derive copy forget
private fn claim(n) -> _frame0 __vive_0 = n, n
private fn read_value(val item:Item) -> k
  using fixed := 3
    with edit item as ..
      k = fixed
fn caller(n) -> result
  let item:Item
  let ..item
  invoke claim(..)?
  pack(item,..)
  result = read_value(item)? + n
""")
    result = subprocess.check_output([CORE / ".lake/build/bin/vive", "run", path, "caller", "9"])
    assert json.loads(result) == {"status": "ok", "result": 12}
    check_framed(work)

    # Both branches share a private place. A lexical shadow ends before
    # the tuple reads that place and a field of another private value.
    fn = export(work, """places: word
struct Field width
private successor x => x + 1
fragment Measure x a b local {width} row extra
  row := Field(0)
  clz row.width x
  ctz {width} x
  if x then invoke successor {width} extra ?
  else {width} = extra = 0
  if x
    extra := 2
    guard extra == 2
  a b = successor(each [row.width extra])?
fn caller extra -> first second original
  expand Measure extra first second
  return first, second, extra
""", [WORD])
    assert observe(fn, 0) == (65, 1, 0)
    assert observe(fn, 8) == (61, 5, 8)
    check_framed(work)

    # Restricted calls must select the lexical swap and its captures.
    # Inside it, the two private functions use different saved places.
    path.write_text("""places: word
private fn swap()
  return
fragment Read src dst
  dst = src
fragment Exchange x y local {saved} spare restore
  static expand i src in [0 x, 1 y]
    {saved}{i} := src
  let spare = fn => {saved}1
  let restore = fn()
    guard {saved}0
    expand Read {saved}0 y
    x = spare()?
  if !try restore()
    x y = 7 11
fn caller value -> result
  first spare = value 7
  let swap = fn()
    expand Exchange first spare
  isolated swap()?
  guard first == 7
  permit[] swap()?
  return first
""")
    for seed, expected in [(0, 11), (3, 3)]:
        result = subprocess.check_output([CORE / ".lake/build/bin/vive", "run", path, "caller", str(seed)])
        assert json.loads(result) == {"status": "ok", "result": expected}
    check_framed(work)
    path.write_text("""proc risky in val x:word ok = err =
  fault
end
private fn swap()
  return
fn caller x:word
  let swap = fn()
    risky(x)?
  isolated swap()?
""")
    denied = subprocess.run([CORE / ".lake/build/bin/vive", "check", path], capture_output=True, text=True)
    assert denied.returncode and "reachable fault" in denied.stderr, denied

    # Inside a physical block only the marked occurrence is private.
    path.write_text("""fragment Bump(slot, n) local {value}
  let {value}:word;
  {value} = 7;
  slot = n +% {value};
proc caller in val vvlocal_7_3_0:word y?:word ok = y err =
surface frame {
  expand Bump(y, vvlocal_7_3_0)
  return ok;
}
end
""")
    result = subprocess.check_output([CORE / ".lake/build/bin/vive", "run", path, "caller", "3"])
    assert json.loads(result) == {"status": "ok", "result": 10}
    check_framed(work)


def check_input_groups(work):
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
    fn = export(work, source, [BYTE, c.c_size_t, WORD] * 2)
    left, right = (c.c_uint8 * 2)(), (c.c_uint8 * 1)(9)
    assert observe(fn, left, 2, 0, right, 1, 0) == (7, 9, 0)
    left[1] = 0
    assert observe(fn, left, 2, 0, right, 1, 1) == (7, 99, 0)
    assert left[1] == 42
    for signature in ("signature Frame(x, ?hidden)", "signature Frame(x) -> y"):
        path = work / "bad.vive"
        path.write_text(f"places: word\n{signature}\nfn f(..Frame) -> y = x\n")
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", path], capture_output=True, text=True)
        assert result.returncode == 1 and "inputs only" in result.stderr


def check_typed_exits(work):
    fn = export(work, """private fn byte_limits n:word -> first last:u8 count:word ! count code:u8 limit:word
  if n > 255 fail n, 2, 255
  return 0, 255, n

fn caller(n:word) -> tag:word size value:word
  if try invoke byte_limits(.., code: status)
    return word(first), count, word(last)
  return word(status), count, limit
""", [WORD])
    check_framed(work)
    assert observe(fn, 8) == (0, 8, 255)
    assert observe(fn, 300) == (2, 300, 255)


def check_imported_input_type(work):
    # The defining file gives its spliced input a checked byte range.
    (work / "next_byte.vive").write_text("""places: u8
signature Input n
fn advance ..Input -> out:word = word(n + 1)
""")
    fn = export(work, """import next_byte.vive
places: word
signature Input n
fn caller ..Input -> a b c
  value = advance(u8(n))?
  return value, n, 1
""", [WORD])
    assert observe(fn, 254) == (255, 254, 1)
    assert not fn(255, *(c.byref(WORD()) for _ in range(3)))


def check_opened_inputs(work):
    source = """places: word
struct Span low high:word
signature Steps(n)
private fn width ..span:&Span -> size = high - low
private fn Span_trim(edit ..span:Span, ..Steps) -> left
  let size = fn(src:ref<Span>) -> count
    return width(&src)?
  let start = fn(span:word)
    low = span
  start(n)?
  return size(&span)?
fn caller(n) -> first last accepted
  span := Span(0, 7)
  on fail return span.low, span.high, 0
  left = span.trim(n)?
  return span.low, left, 1
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 3) == (3, 4, 1)
    assert observe(fn, 8) == (8, 7, 0)
    check_framed(work)
    named = work / "names"
    named.mkdir()
    fn = export(named, """places: word
struct Entry value count step total tag:word
type Snapshot = Entry
private fn advance(edit lhs.value:Entry, edit ..source:Snapshot, edit rhs(count):Entry, step) -> total
  value += step
  count += tag
  tag += 1
  total = source.total + tag
fn caller(n) -> first second summary
  lhs := Entry(..0)
  rhs := Entry(..0)
  source := Entry(11 22 33 44 55)
  result = advance(edit lhs, edit source, edit rhs, n)?
  return lhs.value, rhs.count, result
""", [WORD])
    assert observe(fn, 6) == (6, 55, 100)
    check_framed(named)
    bad = work / "bad.vive"
    # Capturing an edit of the same record conflicts with the closure's shared input.
    bad.write_text(source.replace("    return width", "    low = 1\n    return width"))
    result = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True, text=True)
    assert result.returncode == 1 and "live read span or reference" in result.stderr, result.stderr
    for parameters, body, diagnostic in [
        ("s(low):Span, low:word", "return high", "duplicate local 'low'"),
        ("s(absent):Span", "return 0", "unknown field 's.absent'"),
        ("s(low):&Span", "low = 1\n  return 0", "read-only"),
        ("s[0](low):&slots<Span>", "low = 1\n  return 0", "exclusive slice parameter"),
        ("?..s:Span", "return 0", "vacant parameter"),
        ("s(low)", "return low", "missing type for 's'"),
        ("..s:Span, ..other:Span", "return high", "duplicate local 'low'"),
        ("..s:ref<Span>", "low = 1\n  return high", "read-only"),
        ("take ..s:Span", "drop(s)\n  return high", "not definitely live"),
    ]:
        bad.write_text(f"record Span low high:word\nfn f({parameters}) -> n:word\n  {body}\n")
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True, text=True)
        assert result.returncode == 1 and diagnostic in result.stderr, result.stderr


def check_opened_locals(work):
    source = """places: word
struct Span low high
struct Result value
private fn make n -> out:Span
  guard n
  return Span(n, n + 2)
fn caller n -> first last marker
  on fail return 0, 0, 7
  span(low) := make(n)?
  low += 1
  tail(high) := &span
  ..result := Result(high)
  return span.low, value, result.value
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 3) == (4, 5, 5)
    assert observe(fn, 0) == (0, 0, 7)
    check_framed(work)
    for before, after, diagnostic in [
        ("tail(high)", "..tail", "duplicate local 'low'"),
        ("tail(high)", "tail(missing)", "unknown field 'tail.missing'"),
        ("  ..result", "  high += 1\n  ..result", "read-only"),
        ("  ..result", "  span.low += 1\n  ..result", "overlaps a live loan"),
    ]:
        bad = work / "bad.vive"
        bad.write_text(source.replace(before, after))
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True, text=True)
        assert result.returncode == 1 and diagnostic in result.stderr, result.stderr


def check_borrowed_role(work):
    fn = export(work, """places: word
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
    check_framed(work)
    bad = work / "bad.vive"
    for declaration, body, diagnostic in [
        ("signature edit: meter(value):Meter", "value = 0", "is read-only"),
        ("places: word", "return", "missing named type for borrowed input 'meter'"),
    ]:
        bad.write_text(f"struct Meter value:word\n{declaration}\nfn wrong &meter\n  {body}\n")
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True, text=True)
        assert result.returncode == 1 and diagnostic in result.stderr, result.stderr


def check_selected_inputs(work):
    source = """places: word
struct Range<T,U> low high:T bias:U
type Span = Range<word,word>
struct Box span:Span
signature: source:&Range<word,word> span Bounds:Span
places low take:word edit high:word
signature Bounds(span(low high):&Span)
private fn width ..Bounds bias -> size = high - low + bias
private fn adjustment(..source) -> amount = bias
private fn trim edit span(low bias) high -> left
  let start = fn(span:word)
    low = span
    bias += 1
  start(high)?
  return width(&span, adjustment(&span)?)?
fn caller(n) -> first last adjustment
  box := Box(Span(0, 7, 1))
  on fail return box.span.low, box.span.high, box.span.bias
  size = trim(edit box.span, n)?
  return box.span.low, size, box.span.bias
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 3) == (3, 6, 2)
    assert observe(fn, 8) == (8, 7, 2)
    check_framed(work)


def check_selected_members(work):
    (work / "window.vive").write_text("""places: word
struct Cell payload
struct Window
  span(*):Bounds<Cell>
  marker
struct Bounds<T> first:T limit:word
type Span = Bounds<Cell>
fn lend(row:&Window) -> cell:&Cell@row = &row.first
""")
    source = """import window.vive
places: word
struct Target limit:word
private fn score limit marker n => limit + marker * n
private fn from_row(row(limit):&Window, n) => score(..row ..)?
private fn adjust(edit row(limit):Window, n)
  limit += n
private fn bump(edit cell:Cell)
  cell.payload++
fn caller(n) -> value bound result
  row := Window(Bounds<Cell>(Cell(3), 7), 11)
  adjust(edit row, n)?
  let rows:Window[2]
  array.fill rows row
  rows[1].first.payload += n
  place active = rows[n & 1]
  active.first.bump()?
  row = rows[1]
  copy := Window(..row)
  target := Target(..copy)
  cell := lend(&copy)?
  limit := n
  both := from_row(&copy, n)? + score(..copy .., limit: limit)?
  return cell.payload, target.limit, both
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 4) == (7, 11, 103)
    assert observe(fn, 3) == (7, 10, 79)
    check_framed(work)

    bad = work / "bad.vive"
    for program, diagnostic in [
        ("struct Bad span(first):Span first:word", "duplicate record field"),
        ("struct Bad a(first):Span b(first):Span", "duplicate record field"),
        ("struct Bad span(*):Span limit:word", "duplicate record field"),
        ("struct Bad a(*):Span b(limit):Span", "duplicate record field"),
        ("struct Bad span(missing):Span", "no field 'missing'"),
        ("struct Target limit:word\nfn ranges(row:&Window, limit:word) -> x:Target = Target(..row ..)",
         "ambiguous 'limit' between 'row.span.limit' and local 'limit'"),
        ("struct Target payload:word\nfn ranges(row:&Window) -> x:Target = Target(..row)",
         "has no field 'payload'"),
        ("fn conflict(edit row:Window) -> x:word\n"
         "  cell := lend(&row)?\n  row.span.first.payload = 0\n  return cell.payload",
         "overlaps a live loan"),
    ]:
        bad.write_text("import window.vive\n" + program + "\n")
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True, text=True)
        assert result.returncode and diagnostic in result.stderr, result.stderr


def check_local_types(work):
    (work / "lane.vive").write_text("""types Lane: Packet Header
record LanePacket payload:word derive copy forget
record LaneBox<Packet> field:Packet derive copy forget
private record LaneHeader packet:Packet derive copy forget
private fn LanePacket_offset(packet:&Packet, n:word) -> y:word = packet.payload +% n
private fn LanePacket_next(edit packet:Packet) -> y:word
  packet.payload +%= 1
  return packet.payload
fn lane(x:word) -> result:Header
  let box:LaneBox<word> = LaneBox(x)
  packet := Packet(box.field)
  result = Header(packet)
  result.packet.next()?
fn unwrap(x:ref<Header>) -> y:word = x.packet.offset(0)?
""")
    (work / "ring.vive").write_text("""private type Packet = RingPacket
record RingPacket<T> first second:T derive copy forget
fn ring(x:word) -> result:Packet<word> = Packet(x, x +% 1)
""")
    imports = "import lane.vive\nimport ring.vive\n"
    fn = export(work, imports + """types Lane: Header
fn caller(x:word) -> a b c:word
  let left:Header = lane(x)?
  let right:RingPacket<word> = ring(x)?
  return left.unwrap()?, right.first, right.second
""", [WORD])
    assert observe(fn, 19) == (20, 19, 20)
    check_framed(work)

    path = work / "bad.vive"
    lane = (work / "lane.vive").read_text()
    for place in ["packet", "result.packet"]:
        path.write_text(lane.replace("result.packet.next()?", f"{place}.offset({place}.next()?)?"))
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", path], capture_output=True)
        assert result.returncode == 1 and b"live read span or reference" in result.stderr, result.stderr
    for source, message in [
        ("fn f(x:Packet) -> y:Packet = x\n", "unknown"),
        ("types Lane: Packet Packet\n", "already in scope"),
        ("types Ring: Absent\n", "unknown type 'RingAbsent'"),
        ("private type LanePacket = RingPacket\n", "already in scope"),
        ("types Lane: Packet\nrecord Packet value:word\n", "already in scope"),
        ("types Lane:\n", "expected types Prefix"),
    ]:
        path.write_text(imports + source)
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", path], capture_output=True, text=True)
        assert result.returncode == 1 and message in result.stderr, result.stderr



def check_open_types(work):
    (work / "scope.vive").write_text("""types Lane: *
struct LaneKey value:word
struct LaneItem value:word
struct SignalKey count:word
private record LaneHidden field:word derive copy forget zero(field: word.max)
record LaneBox<Key> value:Key derive copy forget
fn hide(x:word) -> value:Hidden = Hidden(x)
fn reveal(value:Hidden) -> x:word = value.field
""")
    imports = "imports scope\n"
    fn = export(work, imports + """types Signal: *
types Lane: *
types Lane: Key
struct Item exact:word
fn caller(Key:word) -> a b c:word
  let empty:Hidden = ..0
  guard reveal(empty)? == word.max
  let hidden:Hidden = hide(Key)?
  signal := SignalKey(Key +% 1)
  local := Key(signal.count)
  item := Item(local.value +% 1)
  box := Box<Item>(item)
  return reveal(hidden)?, local.value, box.value.exact
""", [WORD])
    assert observe(fn, 7) == (7, 8, 9)
    check_framed(work)

    path = work / "caller.vive"
    for prefixes in [("Lane", "Signal"), ("Signal", "Lane")]:
        source = imports + "".join(f"types {p}: *\n" for p in prefixes)
        path.write_text(source + "fn caller(key:Key) -> y:word = 1\n")
        run = subprocess.run([CORE / ".lake/build/bin/vive", "check", path], capture_output=True, text=True)
        assert run.returncode == 1 and "Key" in run.stderr, run.stderr


def check_local_calls(work):
    (work / "lane.vive").write_text("""calls lane: *
struct LanePacket value:word
private fn lane_adjust(x:word) -> n:word = x +% 2
fn lane_advance(x:word) -> n:word = adjust(x)?
fn lane_echo<T>(x:T) -> value:T = x
fn lane_apply(x:word) -> n:word = 17
fn lane_pack(x:word) -> n:word = 42
fn other_advance(x:word) -> n:word = 50
""")
    imports = "imports lane\n"
    fn = export(work, imports + """types Lane: Packet
calls lane: *
calls other: *
calls lane: advance
namespace other
fn lane_advance(x:word) -> n:word = 100
fn apply(x:word) -> n:word = advance(x)?
fn choose(x:word) -> n:word = apply(x)?
namespace
fn caller(x:word) -> a b c:word
  first := other_choose(x)?
  let second:word
  invoke advance first second ?
  let packet:Packet
  pack packet second
  copy := echo<Packet>(packet)?
  return first, copy.value, lane_advance(first)?
""", [WORD])
    assert observe(fn, 19) == (21, 23, 23)
    check_framed(work)

    path = work / "invalid.vive"
    for source, message in [
        ("fn caller(x:word) -> n:word = adjust(x)?\n", "unknown"),
        ("calls lane: advance advance\n", "already in scope"),
        ("calls lane: *\ncalls other: *\nfn caller(x:word) -> n:word = advance(x)?\n", "ambiguous procedure"),
        ("calls lane: *\nfn caller(advance:word) -> n:word = advance(0)?\n", "unknown procedure"),
        ("calls lane: adjust\n", "unknown procedure 'lane_adjust'"),
        ("calls lane: missing\n", "unknown procedure 'lane_missing'"),
        ("calls lane: advance\nfn advance(x:word) -> n:word = x\n", "already in scope"),
    ]:
        path.write_text(imports + source)
        result = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", path, "caller", "vive_caller"],
                                capture_output=True, text=True)
        assert result.returncode and message in result.stderr, result.stderr


def check_private_calls(work):
    (work / "provider.vive").write_text("""places: word
private fn pair(x) -> a b = x, x
extern c field x -> value = test_field
private fn update(edit x)
  x +%= 1
private fn clear(x) -> y = x
namespace scope
fn read(x) -> y = clear(x)?
""")
    src = work / "client.vive"
    header = "import provider.vive\nplaces: word\nfn client(val x) -> a b\n"
    cmd = [CORE / ".lake/build/bin/vive", "check", src]
    for name, statement, line, remedy in [
        ("pair", "a, b = pair(x)?", 2, "public wrapper"),
        ("field", "a = field(x)?", 3, "pub extern c"),
        ("update", "update(edit x)?", 4, "public wrapper"),
    ]:
        src.write_text(header + f"  {statement}\n  return 0, 0\n")
        result = subprocess.run(cmd, capture_output=True, text=True)
        expected = ["client.vive:4", f"'{name}' is private", f"provider.vive:{line}", remedy]
        assert result.returncode == 1 and all(s in result.stderr for s in expected), result.stderr
    # The imported private `clear` cannot shadow the Core instruction.
    # The importer’s new public name cannot change what clear(x) means inside the provider.
    src.write_text(header + "  clear(x)\n  return 0, 0\nfn scope_clear(x, y) -> z = x\n")
    subprocess.run(cmd, stdout=subprocess.DEVNULL, check=True)


def check_extraction(work):
    helper = """places: word
fn choose(x) -> value ! value
  value = 99
  guard x != 0
  value = x +% 1
"""
    body = """places: word
fn caller(x) -> value accepted input
  accepted, input = 0, x
  invoke choose x value else done
  accepted = 1
  done:
"""
    for form in ("local", "imported", "bound"):
        folder = work / form
        folder.mkdir()
        (folder / "provider.vive").write_text(helper)
        if form == "local":
            text = helper + body
        elif form == "imported":
            text = "import provider.vive\n" + body
        else:
            text = "import reader.vive\nimport provider.vive\n"
            reader = folder / "reader.vive"
            reader.write_text(body)
            entry = folder / "entry.vive"
            entry.write_text(text)
            proc = subprocess.run([CORE / ".lake/build/bin/vive", "check", entry], capture_output=True)
            assert proc.returncode == 1 and b"requires import" in proc.stderr, proc.stderr
            reader.write_text("import\tproc\tchoose\n" + body)
        fn = export(folder, text, [WORD])
        assert observe(fn, 0) == (99, 0, 0)
        assert observe(fn, 4) == (5, 1, 4)


def check_tuple_ranges(work):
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
    fn = export(work, source, [BYTE, c.c_size_t, WORD])
    check_framed(work)
    data = (c.c_uint8 * 1)(42)
    expected = [(3, 3, 17), (0, 0, 1), (0, 0, 42), (1 << 63, 1 << 63, 3), (1, 9, 9), (6, 6, 5), (50, 62, 3), (11, 11, 7)]
    for mode, row in enumerate(expected):
        assert observe(fn, data, 1, mode) == row
    # The failing final operand leaves every output vacant.
    values = [WORD(i) for i in [12, 34, 56]]
    assert not fn(data, 0, 2, *(c.byref(v) for v in values))
    assert [v.value for v in values] == [12, 34, 56]

    path = work / "bad.vive"
    for invalid, message in [("..1, ..2", b"one forwarded argument range"), ("..256, 0.0, tag", b"outside u8")]:
        path.write_text(source.replace("..0, tag", invalid))
        check = [CORE / ".lake/build/bin/nativeC", "export", path, "caller", "vive_caller"]
        result = subprocess.run(check, capture_output=True)
        assert result.returncode == 1 and message in result.stderr


def check_extremum_order(work):
    fn = export(work, """defaults word wrapping
private fn max(edit trace:mutview<word>, id x) =>
  trace[0] = 10 * trace[0] + id
  if !x fail
  x
fn caller(edit trace:mutview<word>, a b c) -> selected nested order
  chosen = min(max(edit trace, 1 a)?, max(edit trace, 2 b)?, max(edit trace, 3 c)?)
  return chosen, min(min(a b), c), trace[0]
""", [OUT, c.c_size_t, WORD, WORD, WORD])
    trace = (WORD * 1)()
    assert observe(fn, trace, 1, 3, 7, 2) == (2, 2, 123)
    trace[0] = 0
    results = [WORD() for _ in range(3)]
    assert not fn(trace, 1, 3, 0, 2, *(c.byref(v) for v in results))
    assert trace[0] == 12
    check_framed(work)


def check_unsigned_extrema(work):
    source = """places: word
struct Level value:u8
private fn score x:u32 -> key:u32
  if x == u32.max return 0
  return x
private fn advance edit x:u16 -> next:u8
  x += 1
  return u8(x)
fn caller src:bytes seed -> peak low count
  best := score(u32(seed))?
  for raw in src.u32le
    key := score(u32(raw))?
    best = max(best key)
  level := Level(0)
  set level(value: max(seed 1))?
  n := u16(level.value & 127)
  let prior:u16
  prior = min(n, advance(edit n)?)
  return best, prior, n
"""
    fn = export(work, source, [BYTE, c.c_size_t, WORD])
    data = (c.c_uint8 * 8)(9, 0, 0, 0, 255, 255, 255, 255)
    assert observe(fn, data, 8, 3) == (9, 3, 4)
    assert observe(fn, data, 0, 255) == (255, 127, 128)
    outputs = [WORD(n) for n in (1, 2, 3)]
    assert not fn(data, 0, 256, *(c.byref(x) for x in outputs))
    assert [x.value for x in outputs] == [1, 2, 3]
    check_framed(work)
    path = work / "bad.vive"
    path.write_text(source.replace("max(best key)", "max(best seed)"))
    bad = subprocess.run([CORE / ".lake/build/bin/vive", "check", path], capture_output=True)
    assert bad.returncode and b"does not fit u32" in bad.stderr


def check_result_cells(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_tuple_columns(work):
    fn = export(work, """places: word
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
    check_framed(work)

    source = work / "caller.vive"
    for expr, diagnostic in [
        ("each [1 2] + each [1 2 3]", ":3:22: S_SYNTAX: expected 2 cells in 'each', found 3"),
        ("each [1 18446744073709551616]", ":3:17: S_SYNTAX: integer does not fit in a word"),
    ]:
        source.write_text(f"places: word\nfn caller n -> x y\n  x y = {expr}\n")
        bad = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", source, "caller", "vive_caller"],
                             capture_output=True, text=True)
        assert bad.returncode and diagnostic in bad.stderr, bad.stderr


def check_tuple_binding(work):
    fn = export(work, """places: word
private fn swap_widths(a:u16, b:u32) -> first:u32, second:u16
  return b, a

fn caller(n) -> a b c
  x, y := u16(n), u32(n +% 1)
  if n
    x y := u16(word(y)), u32(word(x))
    first second := swap_widths(x,y)?
    combined = word(first) * 10 + word(second)
  else
    combined = 0
  return combined, word(x), word(y)
""", [WORD])
    assert observe(fn, 7) == (78, 7, 8)
    assert observe(fn, 0) == (0, 0, 1)


def check_initializer_scope(work):
    fn = export(work, """places: word
private fn tick(edit x) -> v
  x += 1
  return x + 3

fn caller(val x) -> a b c
  outer, inner = 0, 0
  if x
    x:word := tick(edit x)?
    if x
      goto next
      next:
      x := x + 2
      inner = x
    outer = x
  return outer, inner, x
""", [WORD])
    assert observe(fn, 7) == (11, 13, 8)
    assert observe(fn, 0) == (0, 0, 0)


def check_grouped_initializer(work):
    fn = export(work, """private fn bump(edit n:word) -> value:u8
  n +%= 1
  return u8(n)?

fn caller(val n:word) -> a b c:word
  left right:u8 := bump(edit n)?
  left -%= 1
  on fail return word(left), word(right), n
  left = right = bump(edit n)?
  return word(left), word(right), n
""", [WORD])
    assert observe(fn, 3) == (5, 5, 5)
    assert observe(fn, 254) == (254, 255, 256)

    path = work / "invalid.vive"
    for text, diagnostic in [
        ("resource Key serial:word\nfn caller()\n  let one two:Key = Key(1)\n  drop one,two\n",
         "does not permit copying"),
        ("places: word\nfn caller(x)\n  left right:word := x, unused\n", "one initializer"),
    ]:
        path.write_text(text)
        bad = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", path, "caller", "vive_caller"],
                             capture_output=True, text=True)
        assert bad.returncode and diagnostic in bad.stderr, bad.stderr


def check_scalar_order(work):
    fn = export(work, """places: word
fn tick(edit n) -> old
  old = n
  n +%= 1

fn pair_sum(a b) -> result = a +% b

fn caller(edit lane:mutbytes, val n) -> x y end
  lhs = n + tick(edit n)?
  rhs = pair_sum(n,tick(edit n)?)?
  if n == tick(edit n)?
    lane[n] = tick(edit n)?
  i = n -% 3
  lane[i] = move i
  for j in n..tick(edit n)? +% 1
    lane[0] = j
  pos = 1
  write lane[edit pos] u8(tick(edit pos)?)
  lane[3] = pos
  return lhs,rhs,n
""", [BYTE, c.c_size_t, WORD])
    data = (c.c_uint8 * 5)()
    result = observe(fn, data, len(data), 1)
    assert result == (2, 4, 6), result
    assert list(data) == [5, 1, 2, 2, 4], list(data)
    check_framed(work)


def check_framed(work):
    result = subprocess.check_output([CORE / ".lake/build/bin/vive", "coverage", work / "caller.vive", "caller"])
    proof = json.loads(result)["exports"][0]["proofs"]["sourceFramed"]
    assert proof["status"] == "proved", proof["firstUnsupported"]


def check_interval_membership(work):
    fn = export(work, """places: word
private fn tick(edit n) -> old
  old = n
  n +%= 1
fn caller(seed active) -> accepted last n
  n = seed
  accepted = active && n in n..=tick(edit n)?
  last = tick(edit n)? in tick(edit n)?..=tick(edit n)?
  guard seed in 18446744073709551615..=18446744073709551615 else done
  last = if seed in 9..=2 then 0 else 1
  done:
""", [WORD, WORD])
    for seed in (0, 2**64-2, 2**64-1):
        for active in (0, 1):
            assert observe(fn, seed, active) == (active, seed == 2**64-1, (seed+active+3) % 2**64)
    check_framed(work)


def check_signed_intervals(work):
    fn = export(work, """places: word
fn caller(x:i32, lower:i8, upper:i64) -> a b within
  a = x in lower..upper
  b = x in lower..=upper
  within = 0
  guard x in -2..=1 else done
  within = 1
  done:
""", [c.c_int32, c.c_int8, c.c_int64])
    for x in (-2**31, -3, -2, -1, 0, 1, 2, 2**31-1):
        for lo, hi in ((-2, 1), (0, 0), (1, -2), (-128, 2**63-1)):
            assert observe(fn, x, lo, hi) == (lo <= x < hi, lo <= x <= hi, -2 <= x <= 1)
    check_framed(work)


def check_word_conditions(work):
    fn = export(work, """places: word
private fn tick(edit n) -> old
  old = n
  n +%= 1
fn caller(seed) -> low next changed
  n = seed
  saved = n & 7
  while n & 1
    n +%= 1
  if n ^ (if n & 2 then tick(edit n)? else seed)
    return saved, n, 1
  return saved, n, 0
""", [WORD])
    assert observe(fn, 1) == (1, 3, 0)
    assert observe(fn, 3) == (3, 4, 1)
    check_framed(work)


def check_type_policy(work):
    fn = export(work, """type Count = word
signature: tag:u8
signature edit: saved:word
private fn remember(value, saved)
  saved = value

defaults Count wrapping
family Sample operation
  defaults Count checked
  fn operation n => n - 1
instantiate Sample inner

private defaults n => n - 1

defaults Count checked
proc physical in val x:word out?:word ok = out err =
  set out 0
  call remember x out -> done done
done:
  sub out out 1
  return ok
end

fn caller n tag -> inside outside manual
  inside = word(tag)
  if try inner n hit
    inside = hit
  outside = defaults(n)?
  manual = physical(n)?
""", [WORD, c.c_uint8])
    maximum = (1 << 64) - 1
    assert observe(fn, 0, 13) == (13, maximum, maximum)
    assert observe(fn, 2, 13) == (1, 1, 1)
    check_framed(work)


def check_fragment_locals(work):
    fn = export(work, """defaults word wrapping
struct Edge width delta
codes Offset = delta=2
fragment Add dst term copy=term
  dst += copy
fragment Relay dst term
  expand Add dst term
fragment Visit input:word count dst=sum local .. {width}
  static for size axis in [2 width]
    static limit := size
    row := Edge(input.bits[..count], Offset::delta)
    {width} = row.axis
    if {width} then delta = row.delta
    else delta = 0
    for i in ..limit
      term = {width} + delta + i
      expand Relay ..
      ..body
fn caller start -> total last kept
  i limit delta term = start 10 20 30
  sum = 0
  static for bits in [8]
    expand Visit i bits
      i += limit
  return sum, i, delta + term
""", [WORD])
    assert observe(fn, 0) == (1, 20, 50)
    assert observe(fn, 3) == (11, 23, 50)
    assert observe(fn, 259) == (11, 279, 50)
    check_framed(work)


def check_repeated_fragments(work):
    fn = export(work, """defaults word wrapping
fragment Sum dst item:expr local {tmp}
  {tmp} := item + 1
  dst += {tmp}
fragment Pair dst seed local count
  count := seed
  static expand i in [1 1]
    expand Sum count i
  dst += count
fn caller start -> total left right
  total count tmp = start 8 9
  static expand n in [1 1 2]
    Pair total n
  return total, count, tmp
""", [WORD])
    assert observe(fn, 7) == (23, 8, 9)
    check_framed(work)


def check_fragment_defaults(work):
    (work / "catalog_rows.vive").write_bytes((CORE / "std/catalog_rows.vive").read_bytes())
    fn = export(work, """import catalog_rows.vive
defaults word wrapping

fragment Keep dst term copy=term
  dst = copy

fragment Snapshot dst current saved:expr again=saved later=(again + 1)
  current += 1
  expand Keep dst (saved + again + later)

fn caller input -> choices matches snapshot
  key = input
  choices matches = ..0
  expand Cases [1 0, 2 0, 4 1, 8 2, 16 1] (weight, tag) key tag
    choices += weight
    if weight == 2 then key = 1
    if weight == 4 then key = 2
  expand Cases [0 0 1] value input
    matches += 1
  current = input
  expand Snapshot snapshot current current
""", [WORD])
    for n, expected in enumerate([(15, 2, 1), (12, 1, 4), (8, 0, 7), (0, 0, 10)]):
        assert observe(fn, n) == expected
    check_framed(work)


def check_family_defaults(work):
    fn = export(work, """family Sample operation
  places: word
  signature: tag:u8
  fn operation n => n - 1
defaults ..Sample checked wrapping
family Following
  fn later n => n - 1
private fn current n => n - 1

arithmetic checked
instantiate Following
fn caller n tag -> inner outer inherited
  inner = word(tag)
  if try checked n hit
    inner = hit
  outer = current(n)?
  inherited = later(n)?
""", [WORD, c.c_uint8])
    maximum = (1 << 64) - 1
    assert observe(fn, 0, 13) == (13, maximum, maximum)
    assert observe(fn, 2, 13) == (1, 1, 1)
    check_framed(work)


def check_declared_family_defaults(work):
    (work / "lexical.vive").write_text("""codes Method = wrapping=13
family Profile tag=0 T=word
  defaults T wrapping
  fn fallback => tag
  arithmetic checked
defaults ..Profile Method::wrapping
family Following
  fn captured n => n - 1
""")
    fn = export(work, """imports lexical
places: word
family Profile T
  defaults T checked
instantiate Following
private fn direct n => n - 1
defaults ..Profile word wrapping
fn caller n -> ordinary inherited override
  ordinary = fallback()?
  if try direct n hit
    ordinary = hit
  inherited = captured(n)?
  override = n - 1
""", [WORD])
    maximum = (1 << 64) - 1
    assert observe(fn, 0) == (13, maximum, maximum)
    assert observe(fn, 3) == (2, 2, 2)
    check_framed(work)


def check_ambient_mode(work):
    for prefix in ("arithmetic checked ambient\nfn caller", "defaults f64 wrapping ambient\nfn caller",
                   "fn caller [wrapping ambient]"):
        (work / "caller.vive").write_text(f"{prefix} x y:f64 -> :f64 = x + y\n")
        check_framed(work)


def check_prefix_count(work):
    source = """places: word
arithmetic wrapping
record Bound value:word derive copy forget

private fn grow(edit n) -> prior
  prior = n
  n += 1

fn caller(limit) -> count total left
  n = limit
  answer = 0
  for i in ..grow(edit n)?
    answer += i
  row := Bound(n)
  bound := &row
  remaining = 71
  for i in ..bound.value
    remaining -= 1
  for i in ..0
    remaining = 0
  return n, answer, remaining
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 0) == (1, 0, 70)
    assert observe(fn, 4) == (5, 6, 66)
    check_framed(work)


def check_paired_traversal(work):
    fn = export(work, """places: word
signature Rows left right:word[] edit out:mutview<word>

private update ..Rows -> count total ! count total
  count total = ..0
  for i, a b place target in left right out
    if !a continue
    i = 99
    target = a + b
    count += 1
    total += target

fn caller ..Rows -> count total complete
  if try update .. then complete = 1
  else complete = 0
""", [OUT, c.c_size_t] * 3)
    left = (WORD * 3)(4, 0, 9)
    right = (WORD * 3)(2, 5, 8)
    out = (WORD * 3)(0, 99, 0)
    assert observe(fn, left, 3, right, 3, out, 3) == (2, 23, 1)
    assert list(out) == [6, 99, 17]
    out[0] = 0
    assert observe(fn, left, 2, right, 3, out, 1) == (1, 6, 1)
    assert out[0] == 6
    out[0] = 0
    assert observe(fn, left, 3, right, 1, out, 3) == (1, 6, 0)
    assert out[0] == 6
    check_framed(work)

    cells = work / "cells"
    cells.mkdir()
    fn = export(cells, """defaults word wrapping
type LE32 = bytes<u32le>
signature Rows edit dst:mutbytes src:bytes first limit skip

private update ..Rows -> count total ! count total
  count total = ..0
  for i, place x y in dst.u16be src.LE32 over first..limit
    if i == skip continue
    i = 0
    x += y
    count += 1
    total += x

fn caller ..Rows -> count total complete
  if try update .. then complete = 1
  else complete = 0
""", [BYTE, c.c_size_t] * 2 + [WORD] * 3)
    check_framed(cells)
    dst = (c.c_uint8 * 5)(0, 1, 1, 2, 99)
    src = (c.c_uint8 * 8)(4, 0, 0, 0, 6, 0, 0, 0)
    assert observe(fn, dst, 5, src, 8, 0, 3, 2) == (2, 269, 1)
    assert observe(fn, dst, 5, src, 7, 0, 2, 2) == (1, 9, 0)
    assert bytes(dst) == bytes([0, 9, 1, 8, 99])
    large = 1 << 63
    assert observe(fn, dst, 5, src, 8, large, large + 1, large) == (0, 0, 1)
    assert observe(fn, dst, 5, src, 8, large, large + 1, 0) == (0, 0, 0)

    bad = work / "mixed_range.vive"
    bad.write_text("""places: word
fn caller n b limit
  for i unused in n b..limit
    return
""")
    result = subprocess.run([CORE / ".lake/build/bin/nativeC", bad], capture_output=True, text=True)
    assert result.returncode and "numeric range needs a single binder" in result.stderr


def check_filtered_traversal(work):
    fn = export(work, """defaults word wrapping
struct State live
struct Row state(live):State value
signature Scan rows:Row[] edit where:mutbytes

private update ..Scan -> n total ! n total
  n total = ..0
  for i, set row place cell in rows where.u16be where row.live
    i = 0
    if !row.value break
    cell += row.value
    n += 1
    total += cell

fn caller ..Scan -> n total done
  if try update .. then done = 1
  else done = 0
""", [OUT, c.c_size_t, BYTE, c.c_size_t])
    check_framed(work)
    rows = (WORD * 8)(1, 7, 1, 9, 0, 5, 1, 0)
    dst = (c.c_uint8 * 4)(0, 1, 1, 0)
    assert observe(fn, rows, 4, dst, 4) == (2, 273, 1)
    rows[4] = 1
    assert observe(fn, rows, 4, dst, 4) == (2, 289, 0)
    assert bytes(dst) == bytes.fromhex("00 0f 01 12")

    tested = work / "tested"
    tested.mkdir()
    fn = export(tested, """places: word
private choose n -> value
  if !n fail
  return n + 1
fn caller a_1 a_2:bytes -> count total last ! count total last
  count total last = ..0
  static for k in [1 2]
    for where in a_{k} where try choose where v
      count += 1
      total += v
      last = v
""", [BYTE, c.c_size_t] * 2)
    check_framed(tested)
    src = (c.c_uint8 * 3)(1, 0, 3)
    assert observe(fn, src, 3, src, 2) == (3, 8, 2)


def check_record_comparisons(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_selected_place_traversal(work):
    fn = export(work, """defaults word wrapping
struct Entry values:word[2]
fn caller edit rows:mutview<Entry> first limit -> index count sum
  i = first
  place row = rows[i]
  place values = row.values
  i = 0
  visits total = ..0
  for place v in values over ..limit
    v += 1
    visits++
  for x in row.values over ..limit
    total += x
  return i visits total
""", [OUT, WORD, WORD, WORD])
    check_framed(work)
    rows = (WORD * 4)(2, 3, 5, 7)
    assert observe(fn, rows, 2, 1, 2) == (0, 2, 14)
    assert tuple(rows) == (2, 3, 6, 8)
    assert observe(fn, rows, 2, 9, 0) == (0, 0, 0)


def check_place_traversal(work):
    selected = work / "selected"
    selected.mkdir()
    check_selected_place_traversal(selected)

    source = """places: word
arithmetic wrapping
struct Entry values:word[2]
fn caller edit rows:mutview<Entry> first limit skip stop -> sum visits last
  total count value = ..0
  for i, place row in rows over first..limit
    if i >= skip continue
    guard i != stop
    value = i + 1
    i = 0
    row.values[1] += value
    total += row.values[1]
    count += 1
  return total count value
"""
    explicit = source.replace("for i, place row in rows over first..limit", "for i in first..limit\n    place row = rows[i]")
    opened = source.replace("place row in", "place row(values) in").replace("row.values", "values")
    lanes = (2, 10, 5, 20, 8, 30)
    partial = (2, 11, 5, 20, 8, 30)
    updated = (2, 11, 5, 22, 8, 33)
    kept = (999,) * 3
    for name, text in [("explicit", explicit), ("item", source), ("fields", opened)]:
        path = work / name
        path.mkdir()
        fn = export(path, text, [OUT, WORD, WORD, WORD, WORD, WORD])
        check_framed(path)
        for first, limit, skip, stop, ok, out, expected in [
            (0, 3, 9, 9, True, (66, 3, 3), updated),
            (0, 5, 3, 9, True, (66, 3, 3), updated),
            (1, 1, 9, 9, True, (0, 0, 0), lanes),
            (0, 5, 9, 1, False, kept, partial),
            (0, 5, 9, 9, False, kept, updated),
        ]:
            rows = (WORD * len(lanes))(*lanes)
            result = [WORD(v) for v in kept]
            assert fn(rows, 3, first, limit, skip, stop, *(c.byref(v) for v in result)) == ok
            assert tuple(v.value for v in result) == out
            assert tuple(rows) == expected

    # Dispatch on the value read from the place, including the floating layout.
    fn = export(work, """places: word
fn word_next(x:word) => x + 1
fn f32_next(x:f32) -> :f32 = x + x
fn caller edit tags:mutbytes edit pairs:mutbytes<u16le> edit weights:mutbytes<f32le> -> a b c
  for place tag in tags
    tag = tag.next()?
  for place pair in pairs
    pair = pair.next()?
  for place weight in weights
    weight = weight.next()?
  return tags.len pairs.len weights.len
""", [BYTE, WORD] * 3)
    check_framed(work)
    tags = (c.c_uint8 * 2)(0, 254)
    pairs = (c.c_uint8 * 5)(255, 0x12, 0x21, 0xac, 0xa5)
    weights = (c.c_uint8 * 4)(0, 0, 0x80, 0x3f)
    assert observe(fn, tags, 2, pairs, 5, weights, 4) == (2, 2, 1)
    assert bytes(tags) == bytes([1, 255])
    assert bytes(pairs) == bytes.fromhex("00 13 22 ac a5")
    assert bytes(weights) == bytes.fromhex("00 00 00 40")


def check_traversal(work):
    fn = export(work, """places: word
arithmetic wrapping
type Id<T> = T
type Flags = Id<view<bool>>
fn caller(edit data:mutbytes, rows:Flags, first limit) -> sum last before
  v = 0
  for cell in data.u24be
    v += cell
  total = 0
  for i, v in data.u24be over first..limit
    if !v break
    if i == 0 && data.len >= 6
      data.u24be[3] = 4
    total += v
  n = 0
  for i, flag in rows
    if flag
      data[i] = 7
      n += 1
  return total, n, v
""", [BYTE, c.c_size_t, BYTE, c.c_size_t, WORD, WORD])
    check_framed(work)
    data = (c.c_uint8 * 7)(0, 0, 3, 0, 0, 2, 88)
    flags = (c.c_uint8 * 2)(0, 1)
    assert observe(fn, data, 2, flags, 0, 5, 4) == (0, 0, 0)
    assert observe(fn, data, 7, flags, 0, 1, 2) == (2, 0, 5)
    assert observe(fn, data, 7, flags, 2, 0, 2) == (7, 1, 5)
    assert list(data) == [0, 7, 3, 0, 0, 4, 88]
    flags[:] = (1, 2)
    result = [WORD(99) for _ in range(3)]
    outputs = [c.byref(x) for x in result]
    assert not fn(data, 7, flags, 2, 0, 2, *outputs)
    assert data[0] == 7
    data[:] = (0, 0, 0, 0, 0, 6, 88)
    assert observe(fn, data, 7, flags, 0, 0, 3) == (0, 0, 6)
    data[2] = 1
    assert not fn(data, 7, flags, 0, 0, 3, *outputs)
    assert data[5] == 4  # The first edit survives the incomplete third cell.
    wrapped = (1 << 64) // 3 + 1
    assert not fn(data, 7, flags, 0, wrapped, wrapped + 1, *outputs)

    recovery = work / "recovery"
    recovery.mkdir()
    fn = export(recovery, """places: word
arithmetic wrapping
fn caller(src:bytes) -> hits misses total
  hits, misses, total = 0, 0, 0
  on fail goto short
  for x in src.u32le over 0x3fffffffffffffff..0x4000000000000001
    total += x
    hits += 1
    continue
    short:
    misses += 1
""", [BYTE, c.c_size_t])
    check_framed(recovery)
    assert observe(fn, data, 7) == (0, 2, 0)

    records = work / "records"
    records.mkdir()
    fn = export(records, """places: word
struct Sample value:word
signature: row:ref<Sample>, rows:slice<Sample>
private fn observed(row) -> result = row.value
fn caller(rows) -> sum visited saved
  row = 99
  value = 10
  total, count = 0, 0
  for i, row(value) in &rows over ..rows.len
    if i == 1 continue
    total += observed(row)? + value
  for ..row in rows
    if !value break
    count += 1
  return total, count, row + value
""", [OUT, c.c_size_t])
    check_framed(records)
    samples = (WORD * 4)(3, 10, 0, 7)
    assert observe(fn, samples, 4) == (20, 2, 109)
    # Just like a place declaration at the start of the loop body,
    # the opened name conflicts with a declaration in that same scope.
    bad = records / "duplicate.vive"
    text = (records / "caller.vive").read_text()
    bad.write_text(text.replace("    if !value break", "    value := 1"))
    result = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True, text=True)
    assert result.returncode == 1 and "duplicate local 'value'" in result.stderr, result.stderr

    assigned = work / "assigned"
    assigned.mkdir()
    fn = export(assigned, """places: word
struct Row key:word
private fn seed value -> item:Row = Row(value)
fn caller(rows:Row[], first limit) -> last count result
  if first
    seed(100, row)?
  else
    seed(50, row)?
  place ..row
  last count = 0 0
  on fail goto short
  for i, set row in rows over first..limit
    if key == 10 continue
    if !key break
    last = i
    count += 1
  return last count key
  short:
  return last 99 key
""", [OUT, c.c_size_t, WORD, WORD])
    check_framed(assigned)
    assert observe(fn, samples, 4, 2, 1) == (0, 0, 100)
    assert observe(fn, samples, 4, 0, 9) == (0, 1, 0)
    assert observe(fn, samples, 4, 3, 9) == (3, 99, 7)


def check_return_order(work):
    fn = export(work, """places: word
fn bump edit pos -> result
  result = pos
  pos +%= 1
fn caller val n -> pos result input
  pos = n
  return pos, bump(edit pos)?, pos
""", [WORD])
    assert observe(fn, 5) == (5, 5, 6)
    check_framed(work)


def check_partial_tuple(work):
    fn = export(work, """places: word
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
    check_framed(work)


def check_returned_windows(work):
    fn = export(work, """private fn split(src:bytes, cut past:word) -> front back:bytes
  return src[..cut], src[cut..past]
private fn relay(src:bytes, cut past:word) -> left right:bytes
  before after := split(src, cut, past)?
  return before, after
fn caller(src:bytes, cut past:word) -> first second byte:word
  a b := relay(src, cut, past)?
  return a.len, b.len, b[0]
""", [BYTE, c.c_size_t, WORD, WORD])
    data = (c.c_uint8 * 4)(4, 8, 12, 16)
    assert observe(fn, data, 4, 2, 4) == (2, 2, 12)
    # Only the second grant is out of bounds.
    outputs = [WORD(n) for n in (7, 8, 9)]
    assert not fn(data, 4, 2, 5, *(c.byref(out) for out in outputs))
    assert [out.value for out in outputs] == [7, 8, 9]
    check_framed(work)


def check_partial_window(work):
    fn = export(work, """places: word
private fn first edit calls, rows:word[] -> total ! total
  calls +%= 1
  total = 17
  total = rows[0]
private fn head edit calls, input:word[], n =>
  return first(edit calls, input[..n])?
fn caller input:word[], n -> success value calls
  calls = 0
  if try head(calls input n got)
    return 1 got calls
  return 0 0 calls
""", [OUT, WORD, WORD])
    rows = (WORD * 1)(42)
    assert observe(fn, rows, 1, 1) == (1, 42, 1)
    assert observe(fn, rows, 1, 0) == (0, 0, 1)
    assert observe(fn, rows, 1, 2) == (0, 0, 0)
    check_framed(work)


def check_window_expressions(work):
    fn = export(work, """places: word
fn first(src:bytes) -> n = src[0]?
fn advance(edit pos) -> width
  pos +%= 1
  return 1

fn shifted [checked] (src:bytes, x) -> n
  first(src[x + 1,1],n)?

fn caller [wrapping] (src:bytes, val x) -> a b checked
  pos = x + 1
  if try invoke first(src[pos,advance(edit pos)],v)
    result = v
  else
    result = 99
  invoke first(src[..pos -% (x + 1)],base)?
  if try shifted(src,x,shift)
    return result,base,shift
  else
    return result,base,0
""", [BYTE, c.c_size_t, WORD])
    packet = (c.c_uint8 * 3)(7, 8, 9)
    # The count mutates pos after the offset is read. The second window
    # uses that mutation. The last call uses the helper's checked addition.
    for x, expected in [(0, (8, 7, 8)), (1, (9, 7, 9)),
                        (2, (99, 7, 0)), (2**64 - 1, (7, 7, 0))]:
        assert observe(fn, packet, len(packet), x) == expected


def check_buffer_inputs(work):
    fn = export(work, """places: word
mobile record Bank rows:buffer<word>
private fn count<T> rows:T[] => rows.len
private fn grow edit rows:buffer<word> =>
  value = 9
  buffer.put rows value ?
  return rows.len
private fn read rows:word[], length => rows.len + length
private fn both a b:word[] => 100 * a.len + 10 * b.len + a[0] + b[b.len-1]
fn caller seed -> marked forwarded result
  using bank := Bank(..0)
  buffer.reserve bank.rows 4 ?
  guard count(..bank)? == 0
  first = seed
  buffer.put bank.rows first ?
  one = read(&bank.rows, grow(edit bank.rows)?)?
  two = read(..bank, grow(edit bank.rows)?)?
  guard count(bank.rows[..1])? == 1
  invoke both(bank.rows, bank.rows[..grow(edit bank.rows)?], total)?
  return one two total
""", [WORD])
    assert observe(fn, 7) == (3, 5, 356)
    check_framed(work)

    # A temporary descriptor lasts for this call, with ordinary alias checks.
    path = work / "loan.vive"
    declarations = """places: word
private fn select rows:word[] -> result:&word@rows
  result = &rows[0]
private fn edit_and_read edit owner:buffer<word>, rows:word[] => rows.len
fn caller n =>
  using rows:buffer<word> = ..0
"""
    for body, reason in [
        ("  item := select(rows)?\n  return word(item)", "cannot escape the call"),
        ("  return edit_and_read(edit rows, rows)?", "live read span or reference"),
    ]:
        path.write_text(declarations + body + "\n")
        result = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", path, "caller", "vive_caller"],
                                capture_output=True, text=True)
        assert result.returncode and reason in result.stderr, result.stderr


def check_whole_windows(work):
    fn = export(work, """places: word
record Row pair:array<word,2> derive copy forget
fn next(edit i) -> n
  n = i
  i +%= 1
fn width(xs:slice<word>) -> n = xs.len
fn marked(xs:slice<word>, offset) -> n = xs.len + offset
fn write(edit dst:mutbytes, n)
  dst[0] = n
fn caller(edit dst:mutbytes) -> a b c
  let rows:array<Row,1> = ..0
  i := 0
  n := width(rows[next(edit i)?].pair[..])?
  part := width(rows[0].pair[..next(edit i)?])?
  j := 0
  guard marked(rows[next(edit j)?].pair[j..], next(edit j)?)? == 2, j == 2
  pair := rows[0].pair[..]
  invoke width pair[0,part] used ?
  invoke write(edit dst[..],n)?
  seen := dst[..]
  return i, n, seen.len + used
""", [BYTE, c.c_size_t])
    data = (c.c_uint8 * 3)(7, 8, 9)
    assert observe(fn, data, len(data)) == (2, 2, 4)
    assert list(data) == [2, 8, 9]
    assert not fn(None, 0, *(c.byref(WORD()) for _ in range(3)))
    check_framed(work)


def check_open_statement_matches(work):
    source = """places: word
codes Tag = Start=1001 Sample=1004 Skip=1008 Tick=1016 End=1032 Last=1064
fn caller n other, data:bytes -> ordinal priority payload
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
    fn = export(work, source, [WORD, WORD, BYTE, c.c_size_t])
    check_framed(work)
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

    path = work / "bad.vive"
    for body, message in [
        ("match n\n    1 => return 1", "not definitely"),
        ("match data\n    \"hit\" => return 1", "not definitely"),
        ("match n\n    1 | => return 1\n  return 2", "expected =>"),
        ("match n\n    x = 1\n    2 => return 2\n  return 3", "expected a match arm"),
    ]:
        path.write_text("places: word\nfn caller n, data:bytes -> result\n  " + body + "\n")
        bad = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", path, "caller", "vive_caller"],
                             text=True, capture_output=True)
        assert bad.returncode and message in bad.stderr, bad.stderr


def check_match_calls(work):
    source = Path(__file__).with_name("match_calls.vive").read_text()
    fn = export(work, source, [WORD])
    check_framed(work)
    assert observe(fn, 1) == (2, 12, 11)
    assert not fn(0, c.byref(WORD()), c.byref(WORD()), c.byref(WORD()))


def check_inline_codes(work):
    (work / "lane.vive").write_text("""codes Lane = Left Right lookup
fn move_lane(x:word) -> y:word = x + Lane::Right
""")
    source = """codes Phase = Idle Wait=7 Resume
import lane.vive
struct Page words:array<word,Lane.len>
fn caller(x:word) -> a b c:word = Phase::Resume, Lane::Left, move_lane(x)?
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 3) == (8, 0, 4)
    check_framed(work)


def check_code_masks(work):
    source = """places: word
codes Signal
  Idle Retry=6 Fatal=63
end
fn caller(active) -> errors enabled all
  errors = maskof(Signal, Retry, Fatal)
  enabled = active & maskof(Signal, Idle, Retry)
  all = maskof(Signal)
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 255) == (2**63 + 64, 65, 2**63 + 65)
    file = work / "caller.vive"
    file.write_text(source.replace("Fatal=63", "Fatal=64"))
    bad = subprocess.run([CORE / ".lake/build/bin/vive", "check", file], capture_output=True, text=True)
    assert bad.returncode and "Signal::Fatal" in bad.stderr


def check_integer_complement(work):
    fn = export(work, """places: word
type Byte = u8
private fn next(edit n) -> value:Byte
  value = Byte.from_bits(n)
  n +%= 1
fn caller(x) -> low wide signed
  n = x
  low = ~next(edit n)?
  wide = n & ~x
  y := ~i8.from_bits(x)
  return low wide y.bits
""", [WORD])
    for x in (0, 127, 128, 255, 2**64 - 1):
        assert observe(fn, x) == (255 - x % 256, WORD((x + 1) & ~x).value,
                                  WORD(~c.c_int8(x).value).value)
    check_framed(work)


def check_float_endpoints(work):
    fn = export(work, """places: word
types Lane: Sample
type LaneSample = f32
type Index = range<0,7,u16>
type Offset = range<0,7,i16>
type Raw = word
struct Tag inf:word nan:word
family Exponent(read, F)
  private fn read(value:F) -> field:word
    return value.bits[F.fraction_bits,F.exponent_bits]
instantiate Exponent(exponent32, Sample)
instantiate Exponent(exponent64, f64)
fn caller(x) -> a b c
  guard Index.bit_width == 16, word.bit_width == 64, Sample.bit_width == 32
  guard Index.bit_mask == u16.max, Offset.msb_mask == 32768
  guard i8.min.bits == i8(-128).bits, Offset.max.bits == 7
  guard Offset.is_signed, !Index.is_signed, !Raw.is_signed
  guard Raw.from_bits(x).bits == x
  guard exponent32(Sample.inf)? == 255, exponent64(1.0)? == f64.exponent_bias
  narrow := -Sample.inf
  wide := f64.nan
  Sample := Tag(x, Sample.nan.bits)
  a = narrow.bits ^ Sample.inf
  b = wide.bits
  select.eq c x 0 f64.inf.bits Sample.nan
""", [WORD])
    assert observe(fn, 0) == (0xff800000, 0x7ff8000000000000, 0x7ff0000000000000)
    assert observe(fn, 1) == (0xff800001, 0x7ff8000000000000, 0x7fc00000)
    check_framed(work)


def check_member_columns(work):
    (work / "meter.vive").write_text("""codes Mode columns cost:word ratio:f32 label:bytes
  Idle 0x8000000000000007 1.5 "rest"
  Busy 11 0.25 "run"
codes Fee = Basic=19 Full=23
codes DevicePrice columns cost:word<Fee>
  Idle Basic
  Hold Full
codes Status = Missing
""")
    header = """import meter.vive
places: word
types Device: Price
codes: * Mode Price Status
struct Current cost:word
"""
    source = header + """fn caller input -> a b c
  Idle := Current(input)
  let Mode_cost:array<word,1> = ..0
  guard Mode_cost[0] == 0
  rate := Busy.ratio
  text := ::Busy.label
  extra = 0
  static for item in [Busy]
    extra += Mode::item.cost
  return Mode::Idle.cost + Price::Idle.cost + Idle.cost, rate.bits, text.len + ::Hold.cost + extra
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 4) == (2**63 + 30, 0x3e800000, 37)
    check_framed(work)
    file = work / "caller.vive"
    # Missing has the same ordinal as both Idle members.
    for expr in ("Idle.cost", "::Idle.cost", "Missing.cost", "Status::Missing.cost", "Mode::Missing.cost"):
        file.write_text(header + "fn caller => " + expr + "\n")
        bad = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", file, "caller", "vive_caller"],
                             capture_output=True, text=True)
        assert bad.returncode and f"{file}:6:" in bad.stderr, bad.stderr


def check_indexed_columns(work):
    # The two byte columns share the flattened name DeviceBook_code_text.
    fn = export(work, r"""codes DeviceBook columns code_text:bytes u8:u8
  Red "A\0" 12
  Blue "X" 21
codes DeviceBook_code columns text:bytes
  Red "abc"
  Blue ""
types Device: Book
codes: Book::*
places: word
private fn step(edit n) -> index
  index = n
  n +%= 1
fn caller(i) -> first second last
  n := i
  DeviceBook := "ab"
  fixed := Red.code_text
  guard fixed.len == 2
  left := Book.code_text[step(edit n)?]
  right := DeviceBook_code.text[i]
  return left.len, right.len, n + DeviceBook.u8[i]
""", [WORD])
    assert observe(fn, 0) == (2, 3, 98)
    assert observe(fn, 1) == (1, 0, 100)
    assert not fn(2, *(c.byref(WORD()) for _ in range(3)))
    check_framed(work)


def check_member_masks(work):
    source = """places: word
codes Signal
  Read=2 mask=63
end
codes Attr
  columns mask:u32
  Red 19
end
codes: Attr, Signal
struct Row mask:word
fn caller(input) -> ordinal selected both
  row := Row(input)
  bits = ::mask.mask | Attr::Red.mask
  static for item in [Read]
    bits |= Signal::item.mask
  return Signal::mask, bits, Attr.mask[::Red] ^ row.mask
"""
    fn = export(work, source, [WORD])
    assert observe(fn, 14) == (63, 2**63 + 5, 19 ^ 14)
    check_framed(work)
    file = work / "caller.vive"
    file.write_text(source.replace("mask=63", "mask=64"))
    bad = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", file, "caller", "vive_caller"],
                         capture_output=True, text=True)
    assert bad.returncode and "'Signal::mask' does not fit a word mask" in bad.stderr


def check_bit_constructors(work):
    fn = export(work, """places: word
types Lane: Sample Offset
type LaneSample = f32
type LaneOffset = i64
struct View bits:word value:Sample
private fn View_from_bits(h:View, n:word) -> raw:word = h.bits ^ n
private fn mark(edit data:mutbytes, n) -> raw
  data[0] = 1
  return n
fn caller(edit data:mutbytes, n, wide:u64, integer) -> a b c
  sample := Sample.from_bits(mark(edit data, n)?)?
  Sample := View(5, sample)
  offset := Offset.from_bits(integer)
  low := i8.from_bits(integer)
  data[1] = u8.from_bits(low.bits).bits
  let rows:array<View,1> = ..0
  rows[0].value = Sample.value
  return rows[0].value.bits, f64.from_bits(wide).bits, Sample.from_bits(offset.bits ^ low.bits)?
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
    check_framed(work)


def check_signed_rounding(work):
    # The first result is live. Neither signed conversion can refuse.
    fn = export(work, """places: word
fn caller x -> echo low high
  echo = x
  low = f32(i32.from_bits(x)).bits
  high = f64(i64.from_bits(x)).bits
""", [WORD])
    x = 2**63 - 1
    assert observe(fn, x) == (x, 0xbf800000, 0x43e0000000000000)
    assert observe(fn, 0) == (0, 0, 0)
    assert observe(fn, 2**63) == (2**63, 0, 0xc3e0000000000000)
    check_framed(work)


def check_bit_selectors(work):
    source = """places: word
struct Row bits:array<word,2>
private fn read_row(xs:slice<word>) -> value = xs[1]
private fn echo<T>(x:T) -> value:T = x
private fn combine(a b) -> value = a ^ b
private fn reset(edit raw) -> value
  raw = 0
  return raw
private fn mark(edit trace:mutbytes, digit raw) -> value
  trace[0] = 10 * trace[0] + digit
  if digit == 1 then guard raw != 0
  return raw
fn caller(edit trace:mutbytes, raw pos) -> shifted field fraction
  selected := combine(mark(edit trace, 1, raw)?, (mark(edit trace, 2, raw)?).bits[mark(edit trace, 3, pos)?,0])?
  guard f32.nan.bits[23,8] == 255
  saved := selected.bits[..64] & (selected.bits ^ reset(edit selected)?)
  let row:Row = ..0
  row.bits[1] = f64.from_bits(raw).bits[..52]
  low = read_row(row.bits[..2])?
  byte := i8.from_bits(raw)
  offset := u8(60)
  return saved.bits[pos,64], (echo(byte)?).bits[offset,8] ^ raw.bits[pos], low
"""
    for wrapping in [False, True]:
        case = work / str(wrapping)
        case.mkdir()
        mode = "arithmetic wrapping\n" if wrapping else ""
        fn = export(case, mode + source, [BYTE, c.c_size_t, WORD, WORD])
        check_framed(case)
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
    path = work / "caller.vive"
    for count, message in [("pos", "constant bit count"), ("65", "exceeds word width")]:
        path.write_text(source.replace("saved.bits[pos,64]", f"saved.bits[pos,{count}]"))
        bad = subprocess.run([CORE / ".lake/build/bin/vive", "check", path], capture_output=True, text=True)
        assert bad.returncode and message in bad.stderr


def check_scalar_parts(work):
    source = """places: word
type Small = i8
struct Row low high msb
private fn echo<T>(x:T) -> out:T = x
private fn next(edit count, raw) -> item:Small
  count += 1
  return Small.from_bits(raw)
fn caller(raw:word) -> small single wide
  calls = 0
  sign = (next(edit calls, raw)?).msb
  guard calls == 1
  x := Small.from_bits(raw)
  let cells:array<Small,1> = ..0
  cells[0] = x
  guard cells[0].msb == sign && cells[0].high == (echo(x)?).high
  let row:Row = Row(cells[0].low, cells[0].high, sign)
  packed = (row.msb << 8) | (row.high << 4) | row.low
  f := f32.from_bits(raw.low)
  scalar = (f.msb << 32) | (f.high << 16) | f.low
  d := f64.from_bits(raw)
  guard d.msb == raw.msb
  guard (raw ^ 1).low == (raw.low ^ 1)
  guard !f32.nan.msb && f32.nan.high == 0x7fc0 && !f32.nan.bits.high
  guard f64.inf.high == 0x7ff00000 && (-f32.inf).msb
  return packed, scalar, (d.high << 32) | d.low
"""
    fn = export(work, source, [WORD])
    for raw in [0, 129, 255, 0x80000000, 0x8000000000000000, 0x7ff12345ffc123fe,
                0xfff800007f850001]:
        small = (raw & 255) | ((raw & 128) << 1)
        single = (raw & 0xffffffff) | ((raw & 0x80000000) << 1)
        assert observe(fn, raw) == (small, single, raw)
    check_framed(work)


def check_packed_window_edit(work):
    source = """places: word
packed Samples runs:u24be last:u8[8]
private fn middle(edit data:mutbytes<Samples>, count) -> cells:mutbytes<u24be>@data
  return edit data[3,count].runs
private fn advance(edit cells:mutbytes<u24be>, before)
  cells[0] += cells.bytes.len - before
private fn step(edit n) -> before
  before = n
  n = n +% 1
fn caller(edit data:mutbytes<Samples>, count) -> accepted visits value
  i := 0
  on fail return 0, i, 0
  data[step(edit i)?,count].runs[step(edit i)?] += step(edit i)?
  data[0,count].runs[1] += 1
  data[0,count].last = i
  advance(edit data[3,4].runs, step(edit i)?)?
  cells := middle(edit data, 4)?
  return 1, i, cells[0]
"""
    fn = export(work, source, [BYTE, c.c_size_t, WORD])
    data = (c.c_uint8 * 9)()
    assert observe(fn, data, 9, 10) == (0, 1, 0)
    assert observe(fn, data, 9, 5) == (0, 2, 0)
    assert observe(fn, data, 9, 9) == (1, 4, 4)
    assert bytes(data) == bytes([0, 0, 0, 0, 0, 4, 0, 0, 3])
    check_framed(work)


def check_byte_table_window(work):
    class Bytes(c.Structure):
        _fields_ = [("data", BYTE), ("len", c.c_size_t)]

    fn = export(work, """places: word
private fn tick(edit visits, n) -> value
  visits += 1
  return n
private fn width(part:bytes, extra) -> n = part.len + extra
fn caller(rows:bytes[], row size) -> used steps value
  visits := 0
  on fail return 0, visits, 0
  part := rows[tick(edit visits, row)?][..tick(edit visits, size)?]
  tail := width(rows[tick(edit visits, row)?][size..], tick(edit visits, 1)?)?
  if try width(rows[row][..size + 1], 0, more)
    first := rows[row][..size][tick(edit visits, 0)?]
    return more + rows[row][..size].len, visits, first
  return part.len, visits, tail
""", [c.POINTER(Bytes), c.c_size_t, WORD, WORD])
    data = (c.c_uint8 * 3)(42, 17, 91)
    rows = (Bytes * 2)(Bytes(data, 3), Bytes(None, 0))
    assert observe(fn, rows, 2, 0, 1) == (3, 5, 42)
    assert observe(fn, rows, 2, 0, 3) == (3, 4, 1)
    assert observe(fn, rows, 2, 1, 0) == (0, 4, 1)
    # Row lookup, prefix fit and byte access refuse at distinct points.
    assert observe(fn, rows, 2, 2, 1) == (0, 1, 0)
    assert observe(fn, rows, 2, 0, 4) == (0, 2, 0)
    assert observe(fn, rows, 2, 0, 0) == (0, 5, 0)
    check_framed(work)

    selected = work / "selected"
    selected.mkdir()
    fn = export(selected, """places: word
private fn tick(edit visits, tag) -> zero
  visits = visits * 10 + tag
  return 0
private fn width(part:bytes, extra) -> n = part.len + extra
fn caller(rows:bytes[], src:bytes, use at size) -> used steps value
  visits := 0
  on fail return 0, visits, 0
  n := width((if use then src[at..] else rows[at])[..size], tick(edit visits, 1)?)?
  part := (if use then src[at..] else rows[at])[..n]
  x := part[tick(edit visits, 2)?]
  return part.len, visits, x
""", [c.POINTER(Bytes), c.c_size_t, BYTE, c.c_size_t, WORD, WORD, WORD])
    assert observe(fn, rows, 2, data, 3, 1, 2, 1) == (1, 12, 91)
    assert observe(fn, rows, 2, None, 0, 0, 0, 3) == (3, 12, 42)
    assert observe(fn, rows, 2, data, 3, 0, 2, 1) == (0, 0, 0)
    assert observe(fn, rows, 2, data, 3, 1, 2, 2) == (0, 1, 0)
    assert observe(fn, rows, 2, data, 3, 0, 1, 0) == (0, 12, 0)
    check_framed(selected)


def check_byte_table_lengths(work):
    fn = export(work, """places: word
fn caller(left right:bytes, n index side) -> first last size
  on fail return 0 0 0
  if side then head = left[1,n]
  else head = right[1,n]
  width = n
  next := right[..width]
  let rows:bytes[] = [head next]
  item := rows[index]
  width += 1
  longer := left[..width]
  let tails:bytes[] = [longer next]
  part := tails[index]
  return item[0], part[part.len - 1], part.len
""", [BYTE, c.c_size_t, BYTE, c.c_size_t, WORD, WORD, WORD])
    left = (c.c_uint8 * 4)(1, 2, 3, 4)
    right = (c.c_uint8 * 4)(5, 6, 7, 8)
    for side in (0, 1):
        for n in (1, 2, 3):
            args = left, 4, right, 4, n
            assert observe(fn, *args, 0, side) == (2 if side else 6, left[n], n + 1)
            assert observe(fn, *args, 1, side) == (5, right[n - 1], n)
        assert observe(fn, left, 3, right, 4, 3, 0, side) == (0, 0, 0)

    returned = work / "returned"
    returned.mkdir()
    fn = export(returned, """places: word
private fn pair(data:bytes, side) -> bytes@data
  if side then return data[1,2]
  return data[..2]
private fn prefix(data:bytes, side) -> :bytes@data
  if side then return data[..3]
  return data[..2]
fn caller(data:bytes, side index) -> first last size
  on fail return ..0
  let pairs:bytes[] = [pair(data,side)? pair(data,0)?]
  let parts:bytes[] = [prefix(data,side)? pair(data,0)?]
  item := pairs[index]
  part := parts[index]
  return item[0], part[part.len - 1], part.len
""", [BYTE, c.c_size_t, WORD, WORD])
    assert observe(fn, left, 2, 0, 0) == (1, 2, 2)
    assert observe(fn, left, 3, 1, 0) == (2, 3, 3)
    assert observe(fn, left, 3, 1, 1) == (1, 2, 2)
    assert observe(fn, left, 2, 1, 1) == (0, 0, 0)
    check_framed(returned)


def check_nested_window(work):
    source = """places: word
packed Block samples:u24be
private fn tick(edit visits) -> next
  visits += 1
  return visits
private fn write_one(edit dst:mutbytes<u24be>, value)
  dst[0] = value
fn caller(edit data:mutbytes<Block>, size index) -> total steps last
  visits := 0
  on fail return 0, visits, 0
  write_one(edit data[1,size].samples[index,1], tick(edit visits)?)?
  total = 0
  for sample in data[visits,size].samples
    total += sample
    visits += 1
  return total, visits, data[1,size].samples[index,1].bytes[2]
"""
    fn = export(work, source, [BYTE, c.c_size_t, WORD, WORD])
    data = (c.c_uint8 * 8)(*range(8))
    # The byte clip and checked product precede tick. The call checks
    # the final interval after evaluating its remaining operands.
    assert observe(fn, data, 8, 8, 0) == (0, 0, 0)
    assert observe(fn, data, 8, 7, 2**64 // 3 + 1) == (0, 0, 0)
    assert observe(fn, data, 8, 7, 2) == (0, 1, 0)
    assert list(data) == list(range(8))
    assert observe(fn, data, 8, 7, 1) == (0x010204, 3, 1)
    assert list(data) == [0, 1, 2, 3, 0, 0, 1, 7]
    check_framed(work)


def check_endpoint_window(work):
    source = """places: word
packed Block samples:u24be
private fn tick(edit visits) -> next
  visits += 1
  return visits
private fn measured(xs:bytes<u24be>, stamp) -> n = xs.len + stamp
fn caller [wrapping] (row:Block, start stop) -> n steps sum
  visits := start
  on fail return 0, visits, 0
  used := measured(row.samples[tick(edit visits)?..stop], tick(edit visits)?)?
  invoke measured(row.samples[stop..], 0, tail) ?
  for x in row.samples[stop..]
    tail += x
  return used, visits, tail
"""
    fn = export(work, source, [BYTE, c.c_size_t, WORD, WORD])
    data = (c.c_uint8 * 8)(*range(8))
    # The start and order check precede the second tick. Final fit follows it.
    assert observe(fn, data, 8, 2**64 - 1, 2) == (0, 2**64 - 1, 0)
    assert observe(fn, data, 8, 0, 0) == (0, 1, 0)
    assert observe(fn, data, 8, 0, 3) == (0, 2, 0)
    assert observe(fn, data, 8, 0, 1) == (2, 2, 0x030406)
    assert observe(fn, data, 8, 0, 2) == (3, 2, 0)
    check_framed(work)


def check_filtered_layout(work):
    (work / "byte_layouts.vive").write_text((CORE / "std/byte_layouts.vive").read_text())
    fn = export(work, """import byte_layouts.vive
defaults word wrapping

private choose(edit count:word, width:word) =>
  count++
  width

fn caller width -> calls, filtered, plain
  count a b = ..0
  expand LECellWhere(choose(edit count, width)?, cell, width, _, (width <= 4))
    a = width
  expand LECell(choose(edit count, width)?, cell, width, _)
    b = width
  return count a b
""", [WORD])
    check_framed(work)
    assert observe(fn, 4) == (2, 4, 4)
    assert observe(fn, 8) == (2, 0, 8)
    assert observe(fn, 3) == (2, 0, 0)


def check_named_scalar_layout(work):
    (work / "byte_layouts.vive").write_text((CORE / "std/byte_layouts.vive").read_text())
    source = """import byte_layouts.vive
type Samples = BE24
packed Header Samples:u8[0]
struct Counter Samples:array<word,1>
arithmetic wrapping

private fn flip(edit dst:mutbytes<u24be>)
  dst[0] ^= 1

fn caller(edit data:mutbytes, i sample:word) -> byte cell marker:word
  data.Samples[i] = sample
  flip(edit data.BE24[i,1])?
  let ctr:Counter = ..0
  ctr.Samples[0] = data.Header.Samples
  return data.u24be[i], data.Samples[i], ctr.Samples[0]
"""
    fn = export(work, source, [BYTE, c.c_size_t, WORD, WORD])
    data = (c.c_uint8 * 6)(0x70, 0xaa, 0xbb)
    assert observe(fn, data, 6, 1, 0x123456) == (0xaabb12, 0x123457, 0x70)
    out = [WORD(999) for _ in range(3)]
    for length, index in [(5, 1), (6, (1 << 64) // 3 + 1)]:
        assert not fn(data, length, index, 0, *(c.byref(v) for v in out))
        assert bytes(data) == bytes.fromhex("70 aa bb 12 34 57")
        assert all(v.value == 999 for v in out)
    check_framed(work)


def check_scalar_octets(work):
    (work / "byte_layouts.vive").write_text((CORE / "std/byte_layouts.vive").read_text())
    fn = export(work, """import byte_layouts.vive
struct Row data:u8[7]
places: word
arithmetic wrapping

private fn first(src:BE24) => src[0]
private fn flip(edit dst:mutbytes<u24be>, value)
  dst[0] = value ^ 1
private fn next(edit cursor) -> index
  index = cursor
  cursor += 1

fn caller(edit data:mutview<u8>, i) -> count size progress
  let row:Row = ..0
  flip(edit row.data.BE24, first(data.BE24)?)?
  data.BE24[0] = first(row.data.BE24)?
  cells := data.BE24
  extent = cells.bytes.len
  cursor = i
  stride = data.BE24[next(edit cursor)?,1].stride
  return row.data.BE24.len, extent, stride + cursor
""", [BYTE, c.c_size_t, WORD])
    data = (c.c_uint8 * 7).from_buffer_copy(bytes.fromhex("01 23 45 67 89 ab cd"))
    assert observe(fn, data, 7, 1) == (2, 7, 5)
    assert bytes(data) == bytes.fromhex("01 23 44 67 89 ab cd")
    out = [WORD(99) for _ in range(3)]
    assert not fn(data, 7, 2, *(c.byref(v) for v in out))
    assert bytes(data) == bytes.fromhex("01 23 45 67 89 ab cd")
    assert all(v.value == 99 for v in out)
    check_framed(work)

    (work / "caller.vive").write_text("""import byte_layouts.vive
private fn head(src:BE24) -> value:word = src[0]
fn caller(src:&buffer<u8>, i:word) -> count stride sample:word
  raw = head(src.BE24[i,1])?
  return src.BE24.len, src.BE24.stride, raw
""")
    check_framed(work)


def check_named_packed_layout(work):
    (work / "wire_layout.vive").write_text(
        "packed Packet words:u32le Stamp:u16be[3]\npacked Stamp low:u16be[1]\n")
    source = """import wire_layout.vive
places: word
arithmetic wrapping
private fn next(edit index) -> pos
  pos = index
  index += 1
private fn read_stamp(stamp:Stamp) -> bits = stamp.low
fn caller(edit data:mutbytes<Packet>, i payload) -> bytes value visits
  cursor := i
  data.words[next(edit cursor)?] = payload
  data.Stamp = data.Stamp.low ^ 0x0101
  stamp := read_stamp(data.bytes.Stamp[..])?
  return data.len, data.words[i], stamp + cursor
"""
    fn = export(work, source, [BYTE, c.c_size_t, WORD, WORD])
    data = (c.c_uint8 * 5)()
    assert observe(fn, data, 5, 0, 0x12345678) == (5, 0x13345678, 0x5635)
    assert bytes(data) == b"\x78\x56\x34\x13\x01"
    out = [WORD(999) for _ in range(3)]
    assert not fn(data, 4, 0, 0x04030201, *(c.byref(v) for v in out))
    assert bytes(data) == b"\x01\x02\x03\x04\x01"
    assert not fn(data, 5, 1 << 62, 0, *(c.byref(v) for v in out))
    assert bytes(data) == b"\x01\x02\x03\x04\x01"
    assert all(v.value == 999 for v in out)
    check_framed(work)



def check_packed_floats(work):
    (work / "byte_layouts.vive").write_text((CORE / "std/byte_layouts.vive").read_text())
    fn = export(work, """import byte_layouts.vive
places: word
struct Record f32le:array<word,2>
private fn next(edit i) -> at
  at = i
  i +%= 1
fn caller(edit data:mutbytes, order raw wide) -> a b c
  i := 1
  data.f32(order)[next(edit i)?] = f32.from_bits(raw)?
  first := data.f32(order)[1]
  data.f64be[5] = f64.from_bits(wide)
  read data[5] f64be(second)
  write data[1] f32le(first)
  let fields:Record = ..0
  fields.f32le[1] = i
  seen = fields.f32le[1]
  for x in data.LEF32
    seen ^= x.bits
  again := data.f32le[1]
  return again.bits, second.bits, seen
""", [BYTE, c.c_size_t, WORD, WORD, WORD])
    data = (c.c_uint8 * 13)()
    for order, small, wide in [(0, 0x7fa00102, 0x8000000000000000), (3, 0x80000000, 0xfff0000000000042)]:
        expected = b"\0" + small.to_bytes(4, "little") + wide.to_bytes(8, "big")
        seen = 2
        for offset in (0, 4, 8):
            seen ^= int.from_bytes(expected[offset:offset + 4], "little")
        assert observe(fn, data, 13, order, small, wide) == (small, wide, seen)
        assert bytes(data) == expected
    # A short second field preserves the first, written big endian at byte one.
    data[:] = [0x66] * 13
    outputs = [WORD(4), WORD(5), WORD(6)]
    assert not fn(data, 12, 1, 0x3f800000, 7, *(c.byref(x) for x in outputs))
    assert bytes(data) == b"\x66\x3f\x80\0\0" + b"\x66" * 8
    assert [x.value for x in outputs] == [4, 5, 6]
    check_framed(work)


def check_conditional_masks(work):
    source = """places: word
codes Signal
  Read=2 Write=8 Last=63
end
private fn exchange(edit data:mutbytes, x) -> previous
  before = data[0]
  data[0] = x
  return before
fragment Latch(dst, input:expr)
  dst = maskof(Signal, Read, Last: input != 0, # )
    Read: exchange(edit data, input +% 1)?)
fn caller(edit data:mutbytes, Read) -> selected latched seen
  mask = maskof(Signal, Read: exchange(edit data, Read)?, /* ( */
    Write: data[0], Last: data[1])
  expand Latch again Read
  return mask, again, data[0]
"""
    fn = export(work, source, [BYTE, c.c_size_t, WORD])
    data = (c.c_uint8 * 2)(0, 0)
    assert observe(fn, data, len(data), 7) == (256, 2**63 + 4, 8)
    data[1] = 2
    assert observe(fn, data, len(data), 0) == (2**63 + 4, 4, 1)
    # The first condition mutates data before the third refuses.
    result = [WORD(77), WORD(88), WORD(99)]
    assert not fn(data, 1, 9, *(c.byref(x) for x in result))
    assert [x.value for x in result] == [77, 88, 99]
    assert data[0] == 9
    file = work / "caller.vive"
    for text, reason in [
        (source.replace("Last=63", "Last=64").replace("Last: data[1]", "Last: 0"), "Signal::Last"),
        (source.replace("Write: data[0]", "Missing: data[0]"), "caller.vive:14:5:"),
    ]:
        file.write_text(text)
        bad = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", file, "caller", "vive_caller"],
                             capture_output=True, text=True)
        assert bad.returncode and reason in bad.stderr, bad.stderr


def check_trailing_dimensions(work):
    fn = export(work, """places: word
codes Lane
  Lo
  Hi
end
type Pair = word[Lane.len]
type Window = word[]
type Grid = u16[3][2]
private fn part(row:&word[2]) -> cells:word[]@row = row[..]
private fn read(row:word[], Lane:word[]) -> selected = row[Lane.len-1]
private fn flags(a b) -> out = a + b
fn caller(x y) -> value less width
  let row:Pair = ..0
  row[0] = x
  row[1] = y
  let cells:Window
  cells = part(&row)?
  sub := cells[0,1]
  first := read(cells, sub)?
  observed := flags(first<cells[1], y>(x))?
  return first, observed, sizeof<Pair>() + sizeof<Grid>()
""", [WORD, WORD])
    assert observe(fn, 7, 9) == (7, 2, 28)
    assert observe(fn, 9, 7) == (9, 0, 28)

    file = work / "bad.vive"
    for ty, nested in [("&word[]", "slice"), ("ref<word>[]", "reference")]:
        file.write_text(f"type Alias = {ty}\nfn caller() -> size:word = sizeof<Alias>()\n")
        bad = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", file, "caller", "vive_caller"],
                             capture_output=True, text=True)
        assert bad.returncode and f"a borrowed {nested}" in bad.stderr


def check_opened_members(work):
    source = """places: word
codes Light
  go=3 wait=4
end
codes Signal
  off=8
end
codes: Light::*, Signal
struct Row x go:word
private fn go(n) -> value = n + 1
private fn other() -> n
  codes: Signal::* Light
  return off
fn caller(x) -> early local fixed
  row := Row(.., go: wait)
  set row(go: go)?
  first := go(row.go)?
  code := ::go
  band := maskof(Light, go)
  marker := other()?
  text := nameof(Light, wait)
  guard text.len == 4
  second = x
  if x
    let go:word = go + x
    second = go
  return first, second, code + band + marker
"""
    # Grow the imported vocabulary with ordinary names already in use.
    for text in (source, source.replace("wait=4", "wait=4 x=5 row=6 other=7 Light=8 Row=9")):
        with tempfile.TemporaryDirectory(dir=work) as directory:
            fn = export(Path(directory), text, [WORD])
            assert observe(fn, 11) == (4, 14, 19)

    members = """places: word
codes Light = go=3 wait=4
codes Signal = off=8
codes: * Light Signal
fn caller(x) -> mixed qualified explicit
  return x in [go, off, 9], x in Light::[go, wait], x in [::wait, Signal::off]
"""
    flat = members.replace("[go, off, 9]", "[go off 9]").replace("[go, wait]", "[go wait]")
    numeric = """places: word
fn caller(x) -> mixed qualified explicit
  return x in [3 0x8 9], x in [3 4], x in [4 8]
"""
    expanded = """places: word
codes Task = first_stage=3 wait=4 off=8
codes: Task::*
fn caller(x) -> mixed qualified explicit
  static expand k n in [first_stage 9]
    mixed = x in [k off n]
  return mixed, x in ::[first_stage wait], x in [wait off]
"""
    alternatives = members.replace("  return x in [go, off, 9],", """  match x
    go | off | 9 => mixed = 1
    _ => mixed = 0
  return mixed,""")
    mixed = members.replace("wait=4", "wait=4 off=5").replace("codes: * Light Signal", "codes: Light * Signal")
    mixed = mixed.replace("[go, off, 9]", "[::go, off, 9]")
    for body in (members, flat, numeric, expanded, alternatives, mixed):
        with tempfile.TemporaryDirectory(dir=work) as directory:
            fn = export(Path(directory), body, [WORD])
            for x in range(11):
                assert observe(fn, x) == (x in (3, 8, 9), x in (3, 4), x in (4, 8))
            check_framed(Path(directory))

    jumping = """places: word
codes Marker = idle
codes: Marker::*
fn caller(x) -> value a b
  goto start
  done:
  return routed, 0, 0
  start:
  routed = x
  goto done
"""
    assert observe(export(work, jumping, [WORD]), 11) == (11, 0, 0)
    file = work / "caller.vive"
    for text, diagnostic in [
        (jumping.replace("idle", "idle routed"), "Use '::routed' or rename the place"),
        (source.replace("  if x\n    let go:word", "  let go:word").replace("    second = go", "  second = go"),
         "Use '::go' or rename the place"),
        (source.replace("Light::*, Signal", "Light, Signal"), "'wait'"),
        (source.replace("return off", "return wait"), "'wait'"),
        (source.replace("off=8", "off=8 wait=4").replace("Light::*, Signal", "Light::*, Signal::*"),
         "ambiguous code 'wait'. Write 'Light::wait' or 'Signal::wait'"),
        (source.replace("off=8", "off=8 go=3"), "ambiguous code '::go'"),
        (alternatives.replace("Signal = off=8", "Signal = off=8 go=3"), "ambiguous code 'go'"),
        (alternatives.replace("caller(x)", "caller(x go)"), "invalid numeric literal"),
        (members.replace("caller(x)", "caller(x go)"), "expected a literal set member"),
        (flat.replace("go off 9", "1 - 2"), "expected ,"),
        (flat.replace("go off 9", "3off"), "expected ,"),
        (flat.replace("go off 9", "go, off 9"), "expected ,"),
        (flat.replace("go off 9", "go Signal::off"), "expected ,"),
        (members.replace("fn caller(x)", "struct Row go:word\nfn caller(x, ..row:Row)"), "expected a literal set member"),
        (members.replace("Signal = off=8", "Signal = off=8 go=3"), "ambiguous code 'go'"),
        (jumping.replace("idle", "idle routed").replace("return routed,", "return x in [routed],"),
         "Use '::routed' or rename the place"),
    ]:
        file.write_text(text)
        bad = subprocess.run([CORE / ".lake/build/bin/nativeC", "export", file, "caller", "vive_caller"],
                             capture_output=True, text=True)
        assert bad.returncode and diagnostic in bad.stderr, bad.stderr


def check_mutable_child_place(work):
    fn = export(work, """places: word
mobile record Row count:word values:buffer<word>
type Window = mutslice<Row>

private append(edit values:buffer<word>, prior:&word) =>
  let n:word
  ref.word n prior
  buffer.reserve values 1 ?
  buffer.put values n ?
  values[0]

private observe(edit count:word, edit row:&Row)
  count += row.count

private visit(edit left right:Window, n:word) =>
  place row = right[0]
  row.count += n
  let shared:slice<Row>
  slice.view shared right ?
  let read:word = 0
  if try observe read &shared[0]
    drop shared
  else
    drop shared
    fail
  guard read == row.count
  if n & 1 then return append(edit row.values, &row.count)?
  if try append row.values &row.count result then return result
  fail

fn caller(n:word) -> first last appended:word
  using rows:buffer<Row> = ..0
  buffer.reserve rows 2 ?
  for i in ..2
    using on fail row := Row(i ..0)
    buffer.put rows row ?
  let count:word
  if try split.call(visit, rows, 1, n, count)
    return rows[0].count, rows[1].count, count
  fail
""", [WORD])
    for n in (11, 22):
        assert observe(fn, n) == (0, n + 1, n + 1)


def check_layout_queries(work):
    fn = export(work, """struct Cell key:word mark:u8

fn block_size<T>() -> n:word
  size = sizeof<T>()
  if size > alignof<T>() return size
  return 0

fn caller() -> compound scalar nested:word
  return block_size<Cell>()?, block_size<u16>()?, block_size<array<u32,2>>()?
""", [])
    assert observe(fn) == (16, 0, 8)


def main():
    # A loaded library may outlive its test. Give each caller.so a distinct path.
    for check in (
        check_call_assignment, check_indexed_call_assignment, check_wide_call, check_consumed_argument,
        check_nested_static_rows, check_named_literal_rows, check_fragment_inputs, check_grouped_input, check_mixed_template_input, check_template_forwarding,
        check_protected_forwarding, check_fragment_owners, check_layout_queries,
        check_result_selection, check_selected_window, check_inline_statement, check_inline_alternate, check_direct_fragments, check_fragment_bodies, check_tuple_ranges,
        check_local_types, check_open_types, check_local_calls, check_result_cells, check_unsigned_extrema, check_extremum_order, check_tuple_binding, check_tuple_columns, check_column_predicates, check_column_methods, check_trailing_dimensions, check_opened_members,
        check_edit_defaults, check_qualified_inputs, check_typed_result, check_anonymous_results, check_terminal_results, check_ordered_value, check_ordered_assignment, check_indexed_assignment, check_braced_assignment, check_early_rules, check_rule_fallback_names, check_braced_rules, check_alias_order, check_generic_order,
        check_integer_choices, check_inferred_choices,
        check_result_lifetimes, check_tested_operands, check_positional_groups, check_range_groups,
        check_refusal_branch, check_variant_retry, check_constructor_ranges,
        check_imported_field_defaults, check_field_initializers, check_contextual_constructor, check_static_elements, check_static_table, check_array_constructor, check_owned_array, check_checked_constructor,
        check_constructor_replacement, check_variant_payload, check_checked_constructor_move, check_checked_update, check_unit_update,
        check_indexed_methods, check_tested_method, check_signed_coordinates,
        check_indexed_places, check_mutable_child_place, check_computed_places, check_indexed_header,
        check_indexed_octets, check_byte_positions, check_nested_cursor, check_captured_window, check_slot_header,
        check_default_inputs, check_named_call_inputs, check_forwarded_defaults, check_default_results, check_repeated_result, check_widened_frame, check_computed_frame, check_forwarded_results, check_vacant_tuple_paths, check_result_index, check_resident_windows, check_indexed_edit, check_projected_capture,
        check_initializer_scope, check_grouped_initializer, check_scalar_order, check_interval_membership, check_signed_intervals, check_integer_complement,
        check_word_conditions, check_type_policy, check_fragment_locals, check_repeated_fragments, check_fragment_defaults, check_family_defaults, check_declared_family_defaults, check_ambient_mode, check_prefix_count,
        check_paired_traversal, check_filtered_traversal, check_record_comparisons,
        check_place_traversal, check_traversal, check_return_order, check_partial_tuple, check_returned_windows, check_partial_window, check_window_expressions,
        check_buffer_inputs, check_whole_windows, check_projected_ranges, check_named_range_inputs,
        check_fresh_range_inputs, check_forwarded_scope, check_extraction, check_private_calls,
        check_input_groups, check_typed_exits, check_imported_input_type, check_opened_inputs, check_opened_locals, check_borrowed_role, check_selected_inputs,
        check_selected_members, check_bit_constructors, check_signed_rounding, check_bit_selectors, check_scalar_parts,
        check_float_endpoints, check_named_packed_layout, check_named_scalar_layout, check_filtered_layout, check_scalar_octets, check_packed_window_edit, check_nested_window, check_byte_table_window, check_byte_table_lengths, check_endpoint_window, check_packed_floats, check_conditional_masks, check_open_statement_matches, check_match_calls, check_inline_codes, check_code_masks, check_member_masks, check_member_columns, check_indexed_columns,
    ):
        with tempfile.TemporaryDirectory() as directory:
            check(Path(directory))
    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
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

    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """static for i, name in [start, end]
  fn offset_{name} x:word -> result:word = x +% i
places: word
fn caller(x) -> lo hi sum
  lo = offset_start(x)?
  hi = offset_end(x)?
  total = 0
  static expand i, field factor in [hi 2, lo 4]
    total +%= field *% (factor +% i)
  return lo, hi, total
""", [WORD])
        assert observe(fn, 7) == (7, 8, 51)
    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """static for i, offset in 1..4
  fn add_{i}(x:word) -> y:word = x +% offset
codes Cycle = First Second Third
places: word
fn caller(x) -> sum last input
  codes: Cycle
  total = 0
  static expand f in [add_]
    static expand i in ..3
      value = f{(i - 1 + Cycle.len) % Cycle.len}(x)?
      total +%= value
  static expand i in 4..2
    total = {(1 / 0)}
  return total, value, x
""", [WORD])
        for x in (0, 5, 2**64-1):
            assert observe(fn, x) == ((3*x+6) % 2**64, (x+2) % 2**64, x)
        bad = Path(directory) / "negative.vive"
        bad.write_text("fn negative() -> n:word = {(0 - 1)}\n")
        check = subprocess.run([CORE / ".lake/build/bin/vive", "check", bad], capture_output=True)
        assert check.returncode == 1 and b"unsigned word" in check.stderr
    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
fn caller(val x) -> first second total
  static for dst cell bias in [
    a x 1,
    b a 2,
  ]
    dst = cell +% bias
  return a, b, a +% b
""", [WORD])
        for x in (0, 5, 2**64-1):
            assert observe(fn, x) == tuple(n % 2**64 for n in (x+1, x+3, 2*x+4))
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        fn = export(work, """places: word
signature update edit acc, x
private fn fold: update
  acc +%= x
private fn touch x: word -> y ! y
  y = 19
  guard x != 0
  y = x
private fn select(x) => x != 0
fn caller(x) -> packed acc accepted
  select = select(x)?
  lo, high, acc, accepted = 0, 0, 1, 0
  static for (dst, factor) in [(lo, 2), (high, 3)]
    select.nz dst select factor 1
  pack:
  packed = lo *% 10 +% high
  invoke fold acc packed ?
  touch x y else refusal
  accepted = y
  return
  refusal:
  accepted = y
""", [WORD])
        assert observe(fn, 0) == (11, 12, 19)
        assert observe(fn, 5) == (23, 24, 5)

    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
struct Cell left right
fn caller(rows:mutview<Cell>) -> first second cursor
  first second cursor = ..0
  on fail goto done
  static for src dst result in [
    rows[cursor].left rows[cursor].right first,
    rows[cursor].right rows[cursor].left second,
  ]
    static expand from into in [src dst]
      result = from
      cursor += 1
      into = result
  done:
""", [OUT, c.c_size_t])
        rows = (WORD * 6)(5, 10, 8, 30, 0, 0)
        assert observe(fn, rows, 1) == (5, 0, 1)
        assert list(rows) == [5, 10, 8, 30, 0, 0]
        assert observe(fn, rows, 3) == (5, 5, 2)
        assert list(rows) == [5, 10, 8, 5, 5, 0]

    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "walk.vive").write_text("""fragment Next(position)
  position +%= 1
fragment Read(cell, position, one, two)
  one = cell
  expand Next(position)
  two = cell
  expand Next(position)
""")
        fn = export(work, """import walk.vive
places: word
fn caller(src:bytes) -> first second cursor
  first, second, cursor = 91, 92, 0
  on fail goto done
  expand Read(src[cursor], cursor, first, second)
  done:
""", [BYTE, c.c_size_t])
        data = (c.c_uint8 * 2)(3, 7)
        assert [observe(fn, data, size) for size in range(3)] == [
            (91, 92, 0), (3, 92, 1), (3, 7, 2)]
        (work / "cycle.vive").write_text("""fragment Cycle()
  expand Cycle()
fn cycle()
  expand Cycle()
""")
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", work / "cycle.vive"],
                                text=True, capture_output=True)
        assert result.returncode == 1 and "recursive statement fragment" in result.stderr

    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "numbers.vive").write_text("""places: word
fn step(x) -> out = x +% 20
namespace lane
private fn step(x) -> out = x +% 2
fn advance(x) -> out = step(x)?
fn total(step) -> out = advance(step)? +% step
namespace
fn ordinary(x) -> out = step(x)?
""")
        fn = export(work, """import numbers.vive
places: word
fn caller(x) -> named regular total
  a = lane_advance(x)?
  b = ordinary(x)?
  c = lane_total(x)?
  return a, b, c
""", [WORD])
        assert observe(fn, 3) == (5, 23, 8)

    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
private fn step(edit calls, x) -> next ! next
  calls +%= 1
  next = 51
  guard x < 8
  return x +% calls
fn caller(x) -> left right calls
  left, right, calls = 41, 42, 0
  on fail goto done
  if x == 0
    lo = hi = 3
  else
    lo = hi = x
  right = left = step(edit calls, lo)?
  done:
""", [WORD])
        for x, expected in [(0, (4, 4, 1)), (5, (6, 6, 1)), (8, (41, 42, 1))]:
            assert observe(fn, x) == expected

    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "family.vive").write_text("""family Offset(name, delta, enabled)
  places: word
  fn {name}_offset(val x) -> value
    value = x
    static for active target step in [true absent 0, enabled value delta]
      static if step > 0
        static if active
          target +%= step
        static else
          target -%= step
""")
        (work / "offsets.vive").write_text("""import family.vive
instantiate Offset(first, 2, false)
instantiate Offset(second, 5, true)
""")
        fn = export(work, """import offsets.vive
places: word
fn caller(x) -> low high original
  low = first_offset(x)?
  high = second_offset(x)?
  original = x
""", [WORD])
        assert observe(fn, 7) == (5, 12, 7)

    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """codes Op
  compare_lt compare_le
end
codes Relation
  LessEqual Less
end
places: word
private fn relation_lt() -> value = Relation::Less
private fn relation_le() -> value = Relation::LessEqual
fragment Match(code, read, expected)
  if tag == code
    value = read()?
    guard value == expected
    return tag, value, tag == check
fn caller(tag) -> op relation strict
  static for (suffix, kind, first) in [(lt, Less, Op::compare_lt), (le, LessEqual, Op::compare_lt)]
    static for (check, group) in [(first, Relation)]
      expand Match(Op::compare_{suffix}, relation_{suffix}, {group}::{kind})
  fail
""", [WORD])
        assert observe(fn, 0) == (0, 1, 1)
        assert observe(fn, 1) == (1, 0, 0)

    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """codes Op
  cheap costly
end
places: word
static for name in [cheap, costly]
  private fn score_{name}(x) -> y = x + Op::name
fn caller(code) -> tag value okbit
  static for name in [
    cheap, costly
  ]
    if Op::name == code
      v = score_{name}(42)?
      return code, v, 1
  fail
""", [WORD])
        assert observe(fn, 0) == (0, 42, 1)
        assert observe(fn, 1) == (1, 43, 1)

    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "family.vive").write_text("""static for mode in [checked, wrapping]
  arithmetic mode
  fn dec_{mode} x:word -> y:word = x - 1
family Check(name)
  fn name x:word -> y:word
    expand Dec()
arithmetic wrapping
fragment Dec()
  y = x - 1
family Wrap(name)
  fn name x:word -> y:word
    expand Dec()
family Switch(name)
  arithmetic checked
  fn name x:word -> y:word
    expand Dec()
""")
        fn = export(work, """import family.vive
instantiate Wrap(wrap_dec)
arithmetic wrapping
instantiate Check(check_dec)
instantiate Switch(switched)
places: word
fn caller(x select_check) -> low high rest
  a = wrap_dec(x)?
  guard dec_wrapping(x)? == a
  b = 42
  if select_check == 1
    b = check_dec(x)?
  if select_check == 2
    b = switched(x)?
  if select_check == 3
    b = dec_checked(x)?
  return a, b, x - 1
""", [WORD, WORD])
        assert observe(fn, 0, 0) == (2**64 - 1, 42, 2**64 - 1)
        assert observe(fn, 1, 1) == (0, 0, 0)
        for checked in (1, 2, 3):
            assert not fn(0, checked, *(c.byref(WORD()) for _ in range(3)))

    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
private table wrapped u64
  18446744073709551612 18446744073709551615 2 5 8 11 14 17
end
private table varying u8
  3 5 7 9 11 14 15 17
end
fn reverse i =>
  if i == 0 return 8
  if i == 1 return 7
  if i == 2 return 6
  if i == 3 return 5
  if i == 4 return 4
  if i == 5 return 3
  if i == 6 return 2
  fail
fn caller i -> first second third
  x = wrapped[i]
  y = varying[i]
  z = reverse(i)?
  return x y z
""", [WORD])
        for i, value in enumerate((3, 5, 7, 9, 11, 14, 15)):
            assert observe(fn, i) == ((3 * i - 4) % 2**64, value, 8 - i)
        for i in (7, 8, 2**64 - 1):
            assert not fn(i, *(c.byref(WORD()) for _ in range(3)))

    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        fixtures = Path(__file__).with_name("table_rows")
        (work / "data.vive").write_text((fixtures / "data.vive").read_text())
        fn = export(work, (fixtures / "caller.vive").read_text(), [WORD])
        for index, expected in [(0, (2, 377, 120)), (1, (3, 26, 99)),
                                (2, (0, 0, 99)), (2**64 - 1, (0, 0, 99))]:
            assert observe(fn, index) == expected

    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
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

    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
private fn product<T:float>(x y:T) -> out:T = x * y
private fn compute(val xb yb:word) -> out:f32
  let x y:f32
  fp.from_bits(x, xb) ?
  fp.from_bits(y, yb) ?
  return product<f32>(x + y, -y)?
fn caller(val xb yb) -> narrow wide negzero
  let result:f32, x y z copy:f64
  result = compute(xb, yb)?
  narrow = result.bits
  fp.of_word(x, 5)
  fp.of_word(y, 2)
  x, y = y, x
  z = y / x - x
  wide = z.bits
  fp.of_word(z, 0)
  z = product<f64>(z, x)?
  z = -z
  copy = z
  negzero = copy.bits
""", [WORD, WORD])
        assert observe(fn, 0x3fc00000, 0x40000000) == (
            0xc0e00000, 0x3fe0000000000000, 0x8000000000000000)
        assert observe(fn, 0x4b800000, 0x3f800000)[0] == 0xcb800000

    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "selectors.vive").write_text("""mobile record Pair a:word b:word
type PairSource = &Pair
fn Pair_lower(pair:ref<Pair>) -> field:ref<word>@pair, tag:word
  return &pair.a, 1
fn lower(source:PairSource) -> first:&word@source, side:word = source.lower()?
fn upper(pair:PairSource) -> field:ref<word>@pair, tag:word
  return &pair.b, 2
""")
        fn = export(work, """import selectors.vive
places: word
fn caller(val x) -> selected side original
  a = x +% 1
  b = x +% 9
  let pair:Pair
  pack(pair, a, b)
  view = &pair
  on fail goto cleanup
  if x == 0
    field, tag = lower(view)?
  else
    field, tag = upper(view)?
  ref.word(selected, field)
  drop field, view, pair
  return selected, tag, x
  cleanup:
  drop view, pair
  fail
""", [WORD])
        assert observe(fn, 0) == (1, 1, 0)
        assert observe(fn, 4) == (13, 2, 4)
        check_framed(work)

    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
private fn pair<A,B>(val x) -> a b = x, x
fn caller(val input) -> first second less
  if input
    x, y = input, 1
  else
    x, y = 2, 3
  first, second = pair<word,word>(input)?
  less, second = x<y, x
  first = y
""", [WORD])
        for n, expected in [(0, (3, 2, 1)), (1, (1, 1, 0)), (7, (1, 7, 0))]:
            assert observe(fn, n) == expected

    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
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

    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
private record Leaf cells:slots<word> used:word
private record Branch leaf:Leaf
private record Tree branch:Branch
private fn sizes(tree:ref<Tree>) -> used live reserved
  return tree.branch.leaf.used, tree.branch.leaf.cells.len, tree.branch.leaf.cells.capacity
fn caller(n) -> used live reserved
  let cells:slots<word>, leaf:Leaf, branch:Branch, tree:Tree
  slots.init(cells, n) ?
  if n
    marker = 1
    slots.put(cells, 0, marker) else empty
  tag = 4
  pack(leaf, cells, tag)
  pack(branch, leaf)
  pack(tree, branch)
  measured = 0
  with edit tree
    measured = tree.branch.leaf.used
  root = &tree
  sizes(root, ..) else bad_root
  used +%= measured
  drop root, tree
  return
  bad_root:
  drop root, tree
  fail
  empty:
  drop(cells)
  fail
""", [WORD])
        for capacity in (0, 8):
            assert observe(fn, capacity) == (8, int(capacity != 0), capacity)

    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
type Backing<T> = slots<T>
private record Stats len:word capacity:word
private fn observe(table:ref<Backing<word>>, stats:ref<Stats>) -> stored reserved declared
  return table.len, table.capacity, stats.len + stats.capacity
fn caller(n) -> stored reserved declared
  let table:Backing<word>, stats:Stats
  slots.init(table, n) ?
  if n != 0
    value = 17
    slots.put(table, 0, value) else cleanup
  len, capacity = 40, 2
  pack(stats, ..)
  cells = &table
  counts = &stats
  observe(cells, counts, ..) else borrowed
  drop counts, cells, stats, table
  return
  borrowed:
  drop counts, cells, stats
  cleanup:
  drop(table)
  fail
""", [WORD])
        for capacity in (0, 1, 8, 65):
            assert observe(fn, capacity) == (int(capacity != 0), capacity, 42)

    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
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
    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
record Box<T> payload:T
private fn open_box<T>(take box:Box<T>, x) -> result:T, next ! result
  unpack(box, result)
  guard x < 8
  next = x +% 1
private fn split(x) -> low high
  return x & 255, x >> 8
fn caller(val x) -> a b ok
  let box:Box<word>
  payload = x ^ 255
  pack(box, payload)
  split(x, _, _)?
  on fail goto refused
  open_box<word>(box, x, resident, step)?
  return resident, step, 1
  refused:
  return resident, 0, 0
""", [WORD])
        for x in (0, 7, 8, 2**64-1):
            assert observe(fn, x) == (x ^ 255, x + 1 if x < 8 else 0, int(x < 8))
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        provider = work / "pair.vive"
        provider.write_text("mobile record Pair<K,V> key:K value:V\ntype PairOf<V> = Pair<word,V>\n")
        caller = """import pair.vive
places: word
fn caller(val x) -> first second accepted
  let pair:PairOf<word>
  key = x
  value = x ^ 255
  pack(pair, ..)
  on fail goto refused
  with edit pair as other ..
    value = value +% 1
    guard x != 255
  unpack(pair, first, second)
  accepted = 1
  return
  refused:
  unpack(pair, first, second)
  accepted = 0
"""
        fn = export(work, caller, [WORD])
        for x in (0, 255, 2**64-1):
            assert observe(fn, x) == (x, ((x ^ 255)+1) % 2**64, x != 255)
        # A public alias to a private representation does not expose its fields.
        provider.write_text("private " + provider.read_text())
        rejected = subprocess.run([CORE / ".lake/build/bin/vive", "check", work / "caller.vive"],
                                  text=True, capture_output=True)
        assert rejected.returncode == 1 and "unknown record 'PairOf'" in rejected.stderr, rejected.stderr
    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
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
    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), r"""places: word
private fn counted(edit calls, x) -> n
  calls +%= 1
  return x
fn caller(x) -> calls present other
  calls = 0
  present = counted(edit calls, x)? in "\0\x3fA\x80\xffA"
  other = 1
  guard !(x in "\x80\xff") else done
  other = 0
  done:
""", [WORD])
        for x in (*range(257), 2**64-1):
            assert observe(fn, x) == (1, x in (0, 63, 65, 128, 255), x in (128, 255))
    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """places: word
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
    for callee in ("observe", "observe_choice"):
        with tempfile.TemporaryDirectory() as directory:
            fn = export(Path(directory), f"""import {os.path.relpath(Path(__file__).with_suffix('.vive').resolve(), Path(directory).resolve())}
proc caller in val x:word a?:word b?:word accepted?:word ok = a b accepted err =
  call {callee} x a b -> yes no
yes: set accepted 1
  return ok
no: set accepted 0
  return ok
end
""", [WORD])
            for x in (0, 7, 8, 15, 2**64-1):
                assert observe(fn, x) == (x, (x+1) % 2**64, x<8)
    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), f"""import {os.path.relpath(Path(__file__).with_name('read_uvarint.vive'), Path(directory).resolve())}
proc caller in src:bytes width?:word value?:word accepted?:word ok = width value accepted err =
  call read_uvarint src width value -> yes no
yes: set accepted 1
  return ok
no: set accepted 0
  return ok
end
""", [BYTE, c.c_size_t])
        for data, expected in [(b"", (0,0,0)), (b"\xf1", (2,1,0)), (b"\xfb\x12\x34", (5,0x1234,0)),
                               (b"\xf0\x01", (2,241,1)), (b"\xf8\x7f", (2,127,1))]:
            assert observe(fn, (c.c_uint8*len(data)).from_buffer_copy(data), len(data)) == expected
    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), f"""import {os.path.relpath(Path(__file__).with_suffix('.vive').resolve(), Path(directory).resolve())}
proc caller in val x:word value?:word unused?:word accepted?:word ok = value unused accepted err =
  call recover_owned x value ?
  call observe_exchange x unused else refused
  set accepted 1
  return ok
refused: clear value
  return err
end
""", [WORD])
        for x in (0, 2, 3):
            assert observe(fn, x) == (((x+1) << 4) | (3 if x<3 else 7), 30+x, 1)
    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), f"""import {os.path.relpath(Path(__file__).with_suffix('.vive').resolve(), Path(directory).resolve())}
proc caller in src:bytes a?:word b?:word accepted?:word ok = a b accepted err =
  locals at:word
  set at 1
  call read_field_prefix src at a b -> yes no
yes: set accepted 1
  return ok
no: set accepted 0
  return ok
end
""", [BYTE, c.c_size_t])
        data = (c.c_uint8 * 7)(0, 255, 255, 1, 2, 3, 4)
        for size in range(8):
            assert observe(fn, data, size) == (513 if size >= 5 else 91,
                                               1027 if size >= 7 else 92, size == 7)
    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), f"""import {os.path.relpath(Path(__file__).with_suffix('.vive').resolve(), Path(directory).resolve())}
proc caller in val x:word a?:word b?:word accepted?:word ok = a b accepted err =
  call cycle_words x a b ?
  set accepted 1
  return ok
end
""", [WORD])
        assert observe(fn, 17) == (3, 17, 1)
    with tempfile.TemporaryDirectory() as directory:
        source = os.path.relpath(Path(__file__).with_suffix(".vive").resolve(), Path(directory).resolve())
        fn = export(Path(directory), f"""import {source}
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
    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """type Octets = slice<u8>
fn caller(src:Octets, endian:word) -> offset field total:word
  read src[0] u8(start)
  value = src.u16(endian)[start]
  sum := 0
  for item in src.u16be
    sum = sum +% item
  return start, value, sum
""", [BYTE, c.c_size_t, WORD])
        data = (c.c_uint8 * 5)(1, 2, 3, 4, 255)
        assert observe(fn, data, 5, 0) == (1, 0x0302, 0x0406)
        assert observe(fn, data, 5, 1) == (1, 0x0203, 0x0406)
        assert not fn(data, 2, 0, c.byref(WORD()), c.byref(WORD()), c.byref(WORD()))
        check_framed(Path(directory))
    with tempfile.TemporaryDirectory() as directory:
        fn = export(Path(directory), """private fn next(edit n:word) -> i:word
  n += 1
  return 0
fn caller(first count endian:word) -> accepted visits value:word
  let row:array<u8,8> = ..0
  write row[0] u32be(0x10203040)
  n := 0
  on fail return 0, n, 0
  row[first,count].u16le[next(edit n)?] += 1
  row.u32(endian)[4] = row.u32be[0]
  return 1, n, row.u32be[4]
""", [WORD, WORD, WORD])
        assert observe(fn, 1, 6, 1) == (1, 1, 0x10213040)
        assert observe(fn, 1, 6, 0) == (1, 1, 0x40302110)
        assert observe(fn, 1, 8, 1) == (0, 0, 0)
        assert observe(fn, 1, 1, 1) == (0, 1, 0)
        check_framed(Path(directory))
    with tempfile.TemporaryDirectory() as directory:
        for writing in (False, True):
            work = Path(directory).resolve() / ("write" if writing else "read")
            work.mkdir()
            source = os.path.relpath(Path(__file__).with_suffix(".vive").resolve(), work)
            ty = "mutbytes" if writing else "bytes"
            operation = "write_cursor view at" if writing else "read_cursor view at first second"
            summarize = "set observed at" if writing else "mul observed first 65536\n  add observed observed second"
            locals_ = "" if writing else "  locals first:word second:word\n"
            fn = export(work, f"""import {source}
proc caller in view:{ty} observed?:word cursor?:word accepted?:word ok = observed cursor accepted err =
  locals at:word
{locals_}  set at 1
  call {operation} -> yes no
yes: set accepted 1
  jump done
no: set accepted 0
done: set cursor at
  {summarize}
  return ok
end
""", [BYTE, c.c_size_t])
            for size in range(6):
                data = (c.c_uint8 * 5)(77, 7, 8, 9, 88)
                cursor = 4 if size >= 4 else 2 if size >= 2 else 1
                value = cursor if writing else (7 if size >= 2 else 91) * 65536 + (0x0809 if size >= 4 else 92)
                assert observe(fn, data, size) == (value, cursor, size >= 4)
                if writing:
                    assert list(data) == [77, 17 if size >= 2 else 7, 0 if size >= 4 else 8, 2 if size >= 4 else 9, 88]
    print("Core callers observed both tuple outputs and partial decoder results on refusal.")


if __name__ == "__main__":
    main()
