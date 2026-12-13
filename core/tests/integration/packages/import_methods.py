"""Check receiver calls, projected fields and explicit implementation choices."""
from check import run
from scoped_imports import invoke, package


def opened_calls(work):
    declaration = "fn text_decode(x:word) -> n:word = x\n"
    lib = package(work, "decoders", declaration)
    app = package(work, "parser", """calls text: *
calls image: *
fn parse(x:word) -> value:word = decode(x)?
""", "decoders")
    invoke(app)
    for extra, reason in [
        ("struct decode value:word\n", "expected decode"),
        (declaration.replace("text_", "image_"), "ambiguous procedure 'decode'"),
    ]:
        (lib / "lib.vive").write_text(declaration + extra)
        for cache in ("cache", "cold"):
            invoke(app, cache=cache, error=reason)

    package(work, "tones", """module tones;
pub record LanePacket { value:word; }
pub fn lane_shift(x:word) -> n:word { return x; }
pub struct Parcel { n:word; }
""", module="tones")
    reader = package(work, "reader", """import tones as tone
imports arguments
fn relay ..Relay -> n:word = tone.lane_shift(value)?
calls tone.lane: *
types tone.Lane: *
fn parse(x:Packet) -> n:word = shift(tone.lane_shift(x.value)?)?
fn forward(x:tone.LanePacket) -> n:word = parse(x)?
fn Parcel(x:word) -> n:word = x
fn project(tone:word) -> n:word
  let p:tone.Parcel = tone.Parcel(tone)
  return p.n
signature Shape(take Parcel:word, lane_shift:word)
private fn keep(..tone:Shape) -> tone.Parcel
  return
private fn wrap(..tone:Shape) -> :tone.Parcel
  n = move tone.Parcel
  let p:tone.Parcel = tone.Parcel(n)
  if try tone.lane_shift(tone.lane_shift,k)
    return tone.Parcel(p.n +% k)
  fail
fn same_path(n:word) -> word
  x = n
  if !try keep(move x,n)
    fail
  box := wrap(move x,n)?
  return box.n
""", "tones")
    (reader / "arguments.vive").write_text("pub signature Relay value:word\n")
    manifest = reader / "vive.toml"
    manifest.write_text(manifest.read_text() + '[[module]]\nname="reader"\ncore=["lib.vive"]\n')
    invoke(reader)
    assert invoke(reader, "run", "--entry", "reader.same_path", "--inputs", "11")["result"] == 22


def explicit_selections(work):
    base = "fn wire_send(x:word) -> n:word = x\nstruct FrameTag x:word\n"
    provider = package(work, "provider", base) / "lib.vive"
    app = package(work, "local", "calls wire: send\ntypes Frame: Tag\nfn scalar(x:word) -> n:word = x\n",
                  "provider")
    invoke(app)
    for source, problem in ((base + "struct send y:word\n", "already in scope"),
                            (base.splitlines()[0] + "\n", "unknown type")):
        provider.write_text(source)
        for cache in ("cache", "cold"):
            invoke(app, cache=cache, error=problem)


def packed_diamond(work):
    work = work / "packed-diamond"
    work.mkdir()

    # The middle package carries a typed operation that only its consumer uses.
    def pack(name, body, *deps, error=None):
        p = package(work, name, body)
        with (p / "vive.toml").open("a") as manifest:
            for dep in deps:
                manifest.write(f'{dep}={{artifact="../{dep}.vpkg"}}\n')
        invoke(p, "pack", "-o", work / (name + ".vpkg"), error=error)

    pack("numbers", "struct Number value:word\ntype Count = Number\n")
    pack("scoring", "pub fn score(n:&Number):word => n.value\n", "numbers")
    pack("adapter", "fn identity(n:word) -> m:word = n\n", "scoring")
    pack("consumer", "methods score\ntype Counted = Count\npub fn score_of(n:Counted):word => n.score()?\n",
         "numbers", "adapter")


def receiver_calls(work):
    source = """record Counter<T> value:T derive copy forget
type Count = Counter<word>
type Source = &Count
pub fn step(edit c:Count)
  c.value +%= 1
pub fn Counter_value<T>(c:&Counter<T>):T => c.value
pub fn Count_value(c:&Count):word => 17
pub fn ref_value(c:&Count):word => 18
pub fn Source_value(c:&Count):word => 19
"""
    provider = package(work, "counts", source) / "lib.vive"
    body = """record Stage counter:Count derive copy forget
fn read_count(src:Source):word => src.value<word>()?
pub fn run_stage(x:word):word
  let stages:Stage[1] = ..0
  stages[0].counter.value = x
  stages[0].counter.step()?
  return read_count(&stages[0].counter)?
"""
    app = package(work, "stages", "methods step\n" + body, "counts")

    def check(expected, cache="cache"):
        assert invoke(app, "run", "--entry", "run_stage", "--inputs", "7", cache=cache)["result"] == expected

    check(8)
    extra = """pub fn Counter_step(edit c:Count)
  c.value +%= 5
interface Adjust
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
    client.write_text("methods Adjust.step\n" + body)
    check(9)
    client.write_text(body)
    check(12)
    provider.write_text(source)
    for cache in ("cache", "cold"):
        invoke(app, cache=cache, error="no method 'step' selected")

    # An unused selection still binds a name at its declaration.
    client.write_text("methods step, Counter_value as step\n" + body)
    invoke(app, error="already selects 'step'")
    provider.write_text(source + extra)
    client.write_text("methods Adjust.step\npub fn answer():word => 42\n")
    invoke(app)
    provider.write_text(source)
    for cache in ("cache", "cold"):
        invoke(app, cache=cache, error="unknown method 'Adjust.step'")


def qualified_receivers(work):
    service = package(work, "measures", "pub fn grade(n:word):word => n +% 1\n")
    body = "pub fn value(n:word):word => n.score()?\n"
    imports = "import measures as left\nimport measures as right\nmethods right.grade as score\n"
    app = package(work, "graded", imports + body, "measures")
    for p in (service, app):
        with (p / "vive.toml").open("a") as f:
            f.write(f'[[module]]\nname="{p.name}"\ncore=["lib.vive"]\n')
    assert invoke(app, "run", "--entry", "graded.value", "--inputs", "7")["result"] == 8
    (service / "lib.vive").write_text("private fn grade(n:word):word => n +% 1\n")
    invoke(app, error="unknown method 'right.grade'")


def projected_inputs(work):
    source = "struct Limits start spare:word\nfn read_limits() -> row:Limits = Limits(3, 9)\n"
    lib = package(work, "limits", source)
    app = package(work, "rates", """fn charge(start rate:word) -> n:word = start * rate
fn total(rate:word) -> n:word
  limits := read_limits()?
  first := charge(..limits ..)?
  return first + charge(..limits .., rate: rate)?
""", "limits")
    args = ("run", "--entry", "total", "--inputs", "7")
    assert invoke(app, *args)["result"] == 42
    (lib / "lib.vive").write_text(source.replace("spare", "rate"))
    for cache in ("cache", "cold"):
        assert invoke(app, *args, cache=cache)["result"] == 48


def conversion_input(work):
    declaration = "type Counter = u16\n"
    provider = package(work, "counter", declaration)
    app = package(work, "measurement", """private fn code(first:word, second:Counter) -> r:word = first * 10 + word(second)
fn sample(n:word) -> r:word = code(n, Counter(n))?
""", "counter")
    args = ("run", "--entry", "sample", "--inputs", "3")
    assert invoke(app, *args)["result"] == 33
    (provider / "lib.vive").write_text(declaration + "fn Counter(n:word) -> out:Counter = 7\n")
    for cache in ("cache", "cold"):
        assert invoke(app, *args, cache=cache)["result"] == 37


if __name__ == "__main__":
    run(opened_calls, explicit_selections, packed_diamond, receiver_calls,
        qualified_receivers, projected_inputs, conversion_input)
