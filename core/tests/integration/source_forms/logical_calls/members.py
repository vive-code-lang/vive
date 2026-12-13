"""Opened fields and members of selected records."""
import subprocess
import unittest

from caller import Caller, NATIVE, SOURCE, SURFACE, VIVE, WORD, observe


class Members(Caller):
    def test_opaque_payload_of_sealed_reply(self):
        (self.work / "provider.vive").write_text("""pub fn query(x:word) -> reply:Reply => Reply.Found(Alias<word>(x))
type Alias<T> = Hidden<T>
type Hidden<T> = Meter<T>
pub sealed variant Reply = Missing | Found meter:Meter<word> derive forget
pub opaque record Meter<T> read stamp:T secret:word=7 derive forget
""")
        source = """import "provider.vive" (query)
pub fn caller(x:word) -> a b c:word
  state := query(x)?
  match state
    Missing => return 0, 0, 0
    Found(m) => return 1, m.stamp, 0
"""
        assert observe(self.export(source, [WORD]), 19) == (1, 19, 0)
        self.check_framed()
        self.source.write_text(source.replace("m.stamp", "m.secret"))
        self.assert_rejected([VIVE, "check", self.source], "private to its module")

    def test_relocated_nominal_grant(self):
        data = self.work / "state-data.vive"
        data.write_text("""pub opaque record Count<T> read n:word derive copy forget zero(n: 7)
pub fn offset(n:word):word => n + 2
""")
        self.source.write_text("""pub import "state-data.vive" (Count as Bucket, offset as delta)
pub fn score(n:word):word
  row:Bucket<word> := ..0
  return delta(row.n)? + n
""")
        target = self.work / "out" / "moved.vive"
        target.parent.mkdir()
        subprocess.run([SURFACE, "emit-core-export", self.source, "--entry", "score", "-o", target],
                       check=True)
        fn = self.export("""import "out/moved.vive" (Bucket, score, delta)
pub fn caller(n:word) -> a b c:word
  z:Bucket<word> := ..0
  let total:word
  invoke score(n, total)?
  return z.n, total, delta(z.n)?
""", [WORD])
        assert observe(fn, 5) == (7, 14, 9)
        data.write_text(data.read_text().replace(" zero(n: 7)", ""))
        self.assert_rejected([VIVE, "check", target], "does not grant derive zero")

    def test_indented_case_ordinals(self):
        fn = self.export("""pub variant State
  Down
  Up low high:word
  derive copy forget
static codes Tags =
  static for key in State
    {key}
pub fn caller(n:word) -> tag a b:word
  choices:word[State.len] := [3 5]
  s := State.Up(n, 9)
  match s
    Down => return Tags::Down, choices[0], 0
    Up(x,y) => return Tags::Up, choices[State::Up] + x, y
""", [WORD])
        assert observe(fn, 23) == (1, 28, 9)

    def test_generated_product_fields(self):
        fn = self.export("""places: word
static table Channels
  red 5, green 2, blue 0
resource Pulse ..Channels:u8 n=7
record Meter
  ..Channels:u8
  count
  derive forget
pub fn caller(x:word) -> a b c:word
  meter := Meter(4, 3, 2, x)
  pulse := Pulse(1, 2, 3)
  unpack pulse r g blue n
  return word(meter.blue), meter.count, n + word(r)
""", [WORD])
        assert observe(fn, 9) == (2, 9, 8)

    def test_move_opened_field(self):
        source = SOURCE.with_name("opened_moves.vive").read_text()
        fn = self.export(source, [WORD, WORD])
        assert observe(fn, 41, 2) == (41, 4, 1)
        assert observe(fn, 41, 0) == (41, 8, 0)
        self.check_framed()
        self.source.write_text(source.replace("  with move box\n    return", "  return"))
        self.assert_rejected([NATIVE, "export", self.source, "caller", "vive_caller"],
                             "use explicit destructuring")

    def test_opened_inputs(self):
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
        fn = self.export(source, [WORD])
        assert observe(fn, 3) == (3, 4, 1)
        assert observe(fn, 8) == (8, 7, 0)
        self.check_framed()
        fn = self.export("""places: word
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
        self.check_framed()
        bad = self.work / "bad.vive"
        # Capturing an edit of the same record conflicts with the closure's shared input.
        bad.write_text(source.replace("    return width", "    low = 1\n    return width"))
        self.assert_rejected([VIVE, "check", bad], "live read span or reference")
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
            self.assert_rejected([VIVE, "check", bad], diagnostic)

    def test_opened_locals(self):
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
        fn = self.export(source, [WORD])
        assert observe(fn, 3) == (4, 5, 5)
        assert observe(fn, 0) == (0, 0, 7)
        self.check_framed()
        for before, after, diagnostic in [
            ("tail(high)", "..tail", "duplicate local 'low'"),
            ("tail(high)", "tail(missing)", "unknown field 'tail.missing'"),
            ("  ..result", "  high += 1\n  ..result", "read-only"),
            ("  ..result", "  span.low += 1\n  ..result", "overlaps a live loan"),
        ]:
            bad = self.work / "bad.vive"
            bad.write_text(source.replace(before, after))
            self.assert_rejected([VIVE, "check", bad], diagnostic)

    def test_selected_inputs(self):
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
        fn = self.export(source, [WORD])
        assert observe(fn, 3) == (3, 6, 2)
        assert observe(fn, 8) == (8, 7, 2)
        self.check_framed()

    def test_selected_members(self):
        (self.work / "window.vive").write_text("""places: word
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
private fn from_row(row(limit):&Window, n) => score(..row, n)?
private fn adjust(edit row(limit):Window, n)
  limit += n
methods bump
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
  both := from_row(&copy, n)? + score(..copy, limit: limit, n)?
  return cell.payload, target.limit, both
"""
        fn = self.export(source, [WORD])
        assert observe(fn, 4) == (7, 11, 103)
        assert observe(fn, 3) == (7, 10, 79)
        self.check_framed()

        bad = self.work / "bad.vive"
        for program, diagnostic in [
            ("struct Bad span(first):Span first:word", "duplicate record field"),
            ("struct Bad a(first):Span b(first):Span", "duplicate record field"),
            ("struct Bad span(*):Span limit:word", "duplicate record field"),
            ("struct Bad a(*):Span b(limit):Span", "duplicate record field"),
            ("struct Bad span(missing):Span", "no field 'missing'"),
            ("struct Target payload:word\nfn ranges(row:&Window) -> x:Target = Target(..row)",
             "has no field 'payload'"),
            ("fn conflict(edit row:Window) -> x:word\n"
         "  cell := lend(&row)?\n  row.span.first.payload = 0\n  return cell.payload",
             "overlaps a live loan"),
        ]:
            bad.write_text("import window.vive\n" + program + "\n")
            self.assert_rejected([VIVE, "check", bad], diagnostic)

    def test_opened_members(self):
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
            fn = self.export(text, [WORD])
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
            fn = self.export(body, [WORD])
            for x in range(11):
                assert observe(fn, x) == (x in (3, 8, 9), x in (3, 4), x in (4, 8))
            self.check_framed()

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
        assert observe(self.export(jumping, [WORD]), 11) == (11, 0, 0)
        file = self.source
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
            self.assert_rejected([NATIVE, "export", file, "caller", "vive_caller"], diagnostic)

    def test_imported_pair_selectors(self):
        (self.work / "selectors.vive").write_text("""mobile record Pair a:word b:word
type PairSource = &Pair
fn Pair_lower(pair:ref<Pair>) -> field:ref<word>@pair, tag:word
  return &pair.a, 1
fn lower(source:PairSource) -> first:&word@source, side:word = source.lower()?
fn upper(pair:PairSource) -> field:ref<word>@pair, tag:word
  return &pair.b, 2
""")
        fn = self.export("""import selectors.vive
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
        self.check_framed()


if __name__ == "__main__":
    unittest.main()
