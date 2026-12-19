"""Check receiver calls, projected fields and explicit implementation choices."""
import json

from check import run
from scoped_imports import invoke, package


def qualified_selections(work):
    package(work, "tones", """pub record LanePacket value:word
pub fn lane_shift(x:word):word => x
pub record Parcel repr C n:word derive copy forget
""")
    reader = package(work, "reader", """import tones as tone (lane_shift as shift, LanePacket as Packet)
import arguments (Relay)
pub fn relay(..Relay):word => tone.lane_shift(value)
pub fn parse(x:Packet):word => shift(tone.lane_shift(x.value))
pub fn forward(x:tone.LanePacket):word => parse(x)
fn Parcel(x:word):word => x
pub fn project(tone:word):word
  p:tone.Parcel := tone.Parcel(tone)
  return p.n
signature Shape(take Parcel:word, lane_shift:word)
fn keep(..tone:Shape) -> tone.Parcel
  return
fn wrap(..tone:Shape):tone.Parcel
  n := move tone.Parcel
  p:tone.Parcel := tone.Parcel(n)
  if try invoke tone.lane_shift(tone.lane_shift,k)
    return tone.Parcel(p.n +% k)
  fail
pub fn same_path(n:word):word
  x := n
  if !try invoke keep(move x,n)
    fail
  box := wrap(move x,n)
  return box.n
""", "tones")
    (reader / "arguments.vive").write_text("pub signature Relay value:word\n")
    assert invoke(reader, "run", "--entry", "same_path", "--inputs", "11")["result"] == 22


def explicit_selections(work):
    base = "pub fn wire_send(x:word):word => x\npub record FrameTag x:word\n"
    provider = package(work, "provider", base) / "lib.vive"
    app = package(work, "local", """import provider (wire_send as send, FrameTag as Tag)
pub fn scalar(x:word):word => send(x)
""", "provider")
    invoke(app)
    provider.write_text(base + "pub record send y:word\n")
    assert invoke(app, "run", "--entry", "scalar", "--inputs", "31")["result"] == 31
    provider.write_text(base.splitlines()[0] + "\n")
    for cache in ("cache", "cold"):
        invoke(app, cache=cache, error="does not export 'FrameTag'")


def packed_diamond(work):
    work = work / "packed-diamond"
    work.mkdir()

    # The middle package carries a typed operation that only its consumer uses.
    def pack(name, body, *deps, trust=None):
        p = package(work, name, body)
        with (p / "vive.toml").open("a") as manifest:
            for dep in deps:
                manifest.write(f'{dep}={{artifact="../{dep}.vpkg"}}\n')
            if trust:
                manifest.write(f'[native]\ntrust=["{trust}"]\n')
        invoke(p, "pack", "-o", work / (name + ".vpkg"))

    pack("numbers", "pub record Number value:word derive copy forget\npub type Count = Number\n")
    pack("scoring", """import numbers (Number)
pub fn score(n:&Number):word => n.value
interface Read<Item>
  fn lower(self:&Self):Item
  fn upper(self:&Self):Item
pub dynamic Port = Read<word>
""", "numbers")
    # Only the descriptor crosses the package boundary. Its two slots
    # still dispatch through the private contract after re-export.
    pack("adapter", "pub import scoring (score, Port as View)\n", "scoring")
    pack("consumer", """import numbers (Count)
import adapter (View)
methods adapter.score
type Counted = Count
pub fn score_of(n:Counted):word => n.score()
pub fn spread(p:&View):word => p.upper() -% p.lower()
""", "numbers", "adapter", trust="scoring@1/lib.vive")
    adapter = work / "adapter"
    (adapter / "lib.vive").write_text("import scoring (Read)\n")
    invoke(adapter, error="does not export 'Read'")


def private_worker_width(work):
    source = """interface Measure
  fn get(self:&Self,x:u16):word
pub fragment Read(place dst) local f
  using f:Measure := fn => word(x -% 1)
  dst = f.get(0)
"""
    provider = package(work, "measure", source) / "lib.vive"
    app = package(work, "width", """import measure (Read)
pub fn probe() -> dst:word
  expand Read(dst)
""", "measure")
    args = ("run", "--entry", "probe")
    assert invoke(app, *args)["result"] == 65535
    provider.write_text(source.replace("u16", "u32"))
    assert invoke(app, *args)["result"] == 4294967295
    provider.write_text(source)
    assert invoke(app, *args)["result"] == 65535


def partial_layout_queries(work):
    source = """record Owner id:u8 derive copy forget
fn pick<R>(n:R):word => 17
fn steady(n:Owner):word => 19
bind pick<Owner> steady
fn measure<T:integer,R>(n:R):word => T.bit_width +% pick<R>(n)
pub fn size<W:integer>(n:u8):word => measure<W,u8>(n)
"""
    app = package(work, "partialwidth", source)
    needs = invoke(app, "contract")["size"]["requires"]
    assert {"integerLimit": {"type": {"var": {"name": "W"}}, "limit": "width"}} in needs
    path = app / "lib.vive"
    path.write_text(source + "domain Rank = 1..10\npub fn total():word => size<Rank>(0)\n")
    invoke(app, error="no bit width")
    path.write_text(source.replace(":integer", ":float") + "pub fn total():word => size<f32>(0)\n")
    assert not any("integerLimit" in goal for goal in invoke(app, "contract")["size"]["requires"])
    assert invoke(app, "run", "--entry", "total")["result"] == 49
    plain = source.replace(":integer", "").replace("T.bit_width", "all_bits_valid<T>()")
    path.write_text(plain + "pub fn total():word => size<bool>(0)\n")
    needs = invoke(app, "contract")["size"]["requires"]
    assert {"property": {"type": {"var": {"name": "W"}}, "kind": "cObject"}} in needs
    assert invoke(app, "run", "--entry", "total")["result"] == 17


def receiver_calls(work):
    source = """pub record Counter<T> value:T derive copy forget
pub type Count = Counter<word>
pub type Source = &Count
pub fn step(edit c:Count)
  c.value +%= 1
pub fn Counter_value<T>(c:&Counter<T>):T => c.value
pub fn Count_value(c:&Count):word => 17
pub fn ref_value(c:&Count):word => 18
pub fn Source_value(c:&Count):word => 19
"""
    provider = package(work, "counts", source) / "lib.vive"
    body = """record Stage counter:Count derive copy forget
fn read_count(src:Source):word => src.value<word>()
pub fn run_stage(x:word):word
  stages:Stage[1] := ..0
  stages[0].counter.value = x
  stages[0].counter.step()
  return read_count(&stages[0].counter)
"""
    imports = "import counts (Count, Source)\n"
    app = package(work, "stages", imports + "methods counts.step\n" + body, "counts")

    def check(expected, cache="cache"):
        assert invoke(app, "run", "--entry", "run_stage", "--inputs", "7", cache=cache)["result"] == expected

    check(8)
    extra = """pub fn Counter_step(edit c:Count)
  c.value +%= 5
pub interface Adjust
  fn step(edit self:Self)
fn adjust(edit c:Count)
  c.value +%= 2
impl Adjust for Counter<word>
  step = adjust
"""
    provider.write_text(source + extra)
    for cache in ("cache", "cold"):
        check(8, cache)
    client = app / "lib.vive"
    # Aliasing one worker leaves the receiver and the interface independent.
    client.write_text("""import counts (Count, Adjust_step as row_step)
methods counts.step
pub fn run_stage(x:word):word
  row := Count(x)
  row.step()
  row_step(edit row)
  return row.value
""")
    check(10)
    client.write_text("import counts (Adjust as Change, step as Change_step)\n")
    invoke(app, error="conflicting import selection 'Change_step'")
    group = package(work, "group", "pub import counts (Adjust as Change)\n", "counts")
    with (group / "vive.toml").open("a") as f:
        f.write('[[module]]\nname="shared"\nsources=["lib.vive","helper.vive"]\n')
    (group / "helper.vive").write_text("fn Change_step(x:word):word => x\n")
    invoke(group, error="conflicts with interface member 'Change.step'")

    client.write_text(imports + "methods counts.Adjust.step\n" + body)
    check(9)
    client.write_text(imports + body)
    check(12)
    provider.write_text(source)
    for cache in ("cache", "cold"):
        invoke(app, cache=cache, error="no method 'step' selected")

    # An unused selection still binds a name at its declaration.
    client.write_text(imports + "methods counts.step, counts.Counter_value as step\n" + body)
    invoke(app, error="already selects 'counts.step'")
    provider.write_text(source + extra)
    client.write_text("import counts\nmethods counts.Adjust.step\npub fn answer():word => 42\n")
    invoke(app)
    provider.write_text(source)
    for cache in ("cache", "cold"):
        invoke(app, cache=cache, error="unknown method 'counts.Adjust.step'")


def qualified_receivers(work):
    service = package(work, "measures", "pub fn grade(n:word):word => n +% 1\n")
    body = "pub fn value(n:word):word => n.score()\n"
    imports = "import measures.measures as left\nimport measures.measures as right\nmethods right.grade as score\n"
    app = package(work, "graded", imports + body, "measures")
    for p in (service, app):
        with (p / "vive.toml").open("a") as f:
            f.write(f'[[module]]\nname="{p.name}"\nsources=["lib.vive"]\n')
    assert invoke(app, "run", "--entry", "graded.value", "--inputs", "7")["result"] == 8
    (service / "lib.vive").write_text("fn grade(n:word):word => n +% 1\n")
    invoke(app, error="unknown method 'right.grade'")


def template_qualifiers(work):
    rival = package(work, "rival", "pub fn size():word => 33\n")
    source = """pub record Box x:word derive copy forget
pub fn Box_size(box:&Box):word => box.x
pub family Measure(Name)
  pub fn Name(box:&Box):word => box.size()
"""
    firm = package(work, "firm", source, "rival")
    client = """import firm (Box)
instantiate firm.Measure(measure)
pub fn sample():word
  b := Box(7)
  return measure(&b)
"""
    qualifier = "import rival as box\n"
    app = package(work, "observer", qualifier + client, "firm", "rival")
    args = ("run", "--entry", "sample")
    assert invoke(app, *args)["result"] == 7
    (app / "lib.vive").write_text(client)
    (firm / "lib.vive").write_text(qualifier + source)
    assert invoke(app, *args)["result"] == 33

    (rival / "lib.vive").write_text("pub fn other():word => 5\n")
    invoke(firm, "pack", "-o", work / "firm.vpkg")
    manifest = app / "vive.toml"
    manifest.write_text(manifest.read_text().replace('firm="../firm"', 'firm={artifact="../firm.vpkg"}'))
    invoke(app, error="box.size")


def template_selection(work):
    owner = """pub record Box x:word derive copy forget
fn Box_size(box:&Box):word => box.x
fn own(x:word):word => x +% 1
methods own as bump
pub fragment Via(place dst, place items)
  expand Use(dst, items)
pub fragment ViaWith(place dst, place items, syntax pick)
  expand Use(dst, items, pick)
fragment Use(place dst, place items, syntax op=bump)
  dst.x = dst.x . bump()
  dst.x = dst.size() +% items[0].{op}()
"""
    lib = package(work, "library", owner)
    app = package(work, "client", """import library (Box)
fn own(x:word):word => x +% 10
fn size(box:&Box):word => 99
methods own as bump, size
pub fn sample():word
  count := Box(2)
  rows:word[1] := ..0
  rows[0] = 4
  expand library.Via(count,rows)
  expand library.ViaWith(count,rows,bump)
  return count.x
""", "library")
    # The two literals and one default add 1. Only the supplied
    # selector adds 10. Both indexed calls use the stored 4.
    args = ("run", "--entry", "sample")
    assert invoke(app, *args)["result"] == 23
    (lib / "lib.vive").write_text(owner.replace("methods own as bump\n", ""))
    invoke(app, error="no method 'bump' selected")
    (lib / "lib.vive").write_text(owner)
    invoke(lib, "pack", "-o", work / "library.vpkg")
    manifest = app / "vive.toml"
    manifest.write_text(manifest.read_text().replace('library="../library"', 'library={artifact="../library.vpkg"}'))
    assert invoke(app, *args, cache="cold")["result"] == 23


def projected_inputs(work):
    source = "pub record Limits start spare:word derive copy forget\npub fn read_limits() -> row:Limits => Limits(3, 9)\n"
    lib = package(work, "limits", source)
    app = package(work, "rates", """import limits (read_limits)
fn charge(start:word, rate:word=2) -> n:word => start * rate
pub fn total(rate:word) -> n:word
  limits := read_limits()
  first := charge(..limits)
  return first + charge(..limits, rate: rate)
""", "limits")
    args = ("run", "--entry", "total", "--inputs", "7")
    assert invoke(app, *args)["result"] == 27
    (lib / "lib.vive").write_text(source.replace("spare", "rate"))
    for cache in ("cache", "cold"):
        assert invoke(app, *args, cache=cache)["result"] == 48


def nested_worker_captures(work):
    app = package(work, "orders", """interface Order
  fn spend(self:&Self):word
record Note amount:word derive copy forget
record Grid rows:word[1] scale:word derive copy forget
pub fn bill(`true`:word):word
  note := Note(2)
  grid:Grid := ..0
  grid.scale = 13
  prior := fn():word => `true`
  fee := 7
  edit grid.rows[0] as item?
    using top:Order := fn
      using middle:Order := fn
        using bottom:Order := fn => note.amount
        return bottom.spend()
      return middle.spend() +% fee
    item = top.spend() +% grid.scale
  return grid.rows[0] +% prior()
""")
    assert invoke(app, "run", "--entry", "bill", "--inputs", "3")["result"] == 25


def closure_bindings(work):
    authored = "impl Fetch for Coin\n  get = value\n"
    source = """pub interface Fetch
  fn get(edit self:Self) -> value:word
record Coin n:word derive copy forget
fn value(edit coin:Coin):word => coin.n
""" + authored + """fn first(n:word):word
  using action:Fetch := fn => n
  return Fetch.get(edit action)
fn second<T>(n:word):word
  using action:Fetch := fn => n
  return Fetch.get(edit action)
pub fn buy(n:word):word => first(n) +% second<u8>(n)
"""
    mint = package(work, "mint", source)
    grant = invoke(mint, "contract", "--entry", "Fetch_get")
    bindings = invoke(mint, "interface")["contracts"]["bindings"]
    (mint / "grant.json").write_text(json.dumps(grant))
    manifest = mint / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="grant.json"'))
    renamed = source.replace("first", "local").replace("second", "generic")
    (mint / "lib.vive").write_text(renamed)
    assert invoke(mint, "run", "--entry", "buy", "--inputs", "17")["result"] == 34
    assert invoke(mint, "interface")["contracts"]["bindings"] == bindings
    (mint / "lib.vive").write_text(renamed.replace(authored, ""))
    invoke(mint, "check", error="Fetch_get.bindings changed")


def conversion_input(work):
    declaration = "pub type Counter = u16\n"
    provider = package(work, "counter", declaration)
    app = package(work, "measurement", """import counter (Counter)
fn code(first:word, second:Counter) -> r:word => first * 10 + word(second)
pub fn sample(n:word) -> r:word => code(n, Counter(n))
""", "counter")
    args = ("run", "--entry", "sample", "--inputs", "3")
    assert invoke(app, *args)["result"] == 33
    source = provider / "lib.vive"
    worker = "(n:word) -> out:Counter => 7\n"
    source.write_text(declaration + "fn Counter" + worker)
    invoke(app, *args, error="procedure 'Counter' conflicts with a type")
    source.write_text(declaration + "fn counter" + worker)
    assert invoke(app, *args)["result"] == 33
    source.write_text(declaration + "pub fn Counter" + worker)
    invoke(app, *args, error="public procedure 'Counter' conflicts with a public type")
    source.write_text(declaration + "pub fn make" + worker)
    assert invoke(app, *args)["result"] == 33
    client = app / "lib.vive"
    client.write_text(client.read_text().replace("Counter(n)", "counter.make(n)"))
    for cache in ("cache", "cold"):
        assert invoke(app, *args, cache=cache)["result"] == 37


if __name__ == "__main__":
    run(qualified_selections, explicit_selections, packed_diamond, private_worker_width, partial_layout_queries,
        receiver_calls, qualified_receivers, template_qualifiers, template_selection, projected_inputs,
        conversion_input, closure_bindings, nested_worker_captures)
