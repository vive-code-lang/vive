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
    pack("scoring", "fn Number_score(n:&Number) -> s:word = n.value\n", "numbers")
    pack("adapter", "fn identity(n:word) -> m:word = n\n", "scoring")
    pack("consumer", "type Counted = Count\nfn score_of(n:Counted) -> s:word = n.score()?\n",
         "numbers", "adapter")

    # Both branches pack the same full name. Only one exports its receiver spelling.
    reader = "fn score_of(n:Count) -> s:word = n.score()?\n"
    for marked, unmarked in (("left", "right"), ("right", "left")):
        for branch in ("left", "right"):
            receiver = " for Number" if branch == marked else ""
            pack("scoring", f"namespace grade{receiver}\nfn score(n:&Number) -> s:word = n.value\n", "numbers")
            pack(branch, f"fn {branch}_id(x:word) -> y:word = x\n", "scoring")
        pack("consumer", reader, "left", "right")
        pack("consumer", reader, unmarked, error="n.score")


def receiver_calls(work):
    source = """struct Counter<T> value:T
type Count = Counter<word>
fn step(edit c:Count)
  c.value +%= 1
fn read_count<T>(c:&Counter<T>) -> n:T = c.value
"""
    lib = package(work, "counts", source)
    app = package(work, "stage", """struct Stage counter:Count
fn run_stage(x:word) -> n:word
  let c:Count = .(x)
  stage := Stage(c)
  stage.counter.step()?
  return stage.counter.read_count()?
""", "counts")
    indexed = package(work, "stages", """struct Stage counter:Count
fn run_stage(x:word) -> n:word
  let stages:Stage[1] = ..0
  stages[0].counter.value = x
  stages[0].counter.step()?
  return stages[0].counter.read_count()?
""", "counts")

    args = ("run", "--entry", "run_stage", "--inputs", "7")

    def check(expected, cache="cache"):
        for client in (app, indexed):
            assert invoke(client, *args, cache=cache)["result"] == expected

    check(8)
    (lib / "lib.vive").write_text(source + "fn Counter_step(edit c:Count)\n  c.value +%= 5\n")
    for cache in ("cache", "cold"):
        check(12, cache)

    impl = """interface Adjust
  fn step(edit self:Self)
impl Adjust for Counter<word>
  step = adjust
"""
    source += "fn adjust(edit c:Count)\n  c.value +%= 2\n"
    (lib / "lib.vive").write_text(source)
    check(8)
    (lib / "lib.vive").write_text(source + impl)
    for cache in ("cache", "cold-bound"):
        check(9, cache)
    (lib / "lib.vive").write_text(source + impl + impl.replace("Adjust","Advance"))
    for cache in ("cache", "cold-conflict"):
        for client in (app, indexed):
            invoke(client, cache=cache, error="ambiguous method 'step'")

    # Explicit types specialize the selected method. Publishing an interface
    # must still displace a free procedure in an unchanged cached caller.
    for client in (app, indexed):
        path = client / "lib.vive"
        path.write_text(path.read_text().replace(".step()", ".step<Count>()")
                        .replace(".read_count()", ".score<Count,word>()"))
    methods = source + impl + "fn score<A,B>(c:&A) -> :word = 31\n"
    (lib / "lib.vive").write_text(methods)
    check(31)
    (lib / "lib.vive").write_text(methods + """interface Reader
  type Output
  fn score(self:&Self) -> :Output
impl<T> Reader for Counter<T>
  type Output = T
  score = read_count
""")
    check(9)
    check(9, "cold-explicit")

    (app / "lib.vive").write_text("""fn init(x:word) -> n:word = x
private fn grow_to(edit data:buffer<u8>, size:word)
  buffer.reserve data size ?
fn run_stage(buffer:word) -> n:word
  let owner:buffer<u8>
  buffer.init(owner,0)?
  on fail drop(owner)
  owner.grow_to(buffer)?
  n = owner.capacity
  drop owner
""")
    assert invoke(app, *args)["result"] == 7
    (app / "lib.vive").write_text("""private fn retire(take c:Count)
  drop(c)
fn close_counter(take c:Count)
  c.retire()?
""")
    invoke(app, error="Pass 'move c'")


def receiver_namespaces(work):
    storage = "struct Counter<T> value:T\ntype Count = Counter<word>\n"
    step = "fn step(edit c:Count)\n  c.value +%= 1\n"
    package(work, "counted", storage + "namespace amber for Count\n" + step)
    rival = package(work, "rival", "namespace blue\n" + step, "counted")
    source = """type Local = Count
fn stage(x:word) -> n:word
  let c:Local = .(x)
  c.step()?
  return c.value
"""
    scoped = """namespace tally
private fn amber_step(edit c:Count)
  c.value = 99
"""
    app = package(work, "usingcounts", scoped + source, "counted", "rival")
    args = ("run", "--entry", "stage", "--inputs", "7")
    assert invoke(app, "run", "--entry", "tally_stage", "--inputs", "7")["result"] == 8
    (rival / "lib.vive").write_text("namespace blue for Count\n" + step)
    for cache in ("cache", "cold-rival"):
        invoke(app, cache=cache, error="ambiguous method 'step'")
    (app / "lib.vive").write_text(source.replace("c.step()", "amber_step(edit c)"))
    assert invoke(app, *args)["result"] == 8
    (app / "lib.vive").write_text(step.replace("+%= 1", "+%= 3") + source)
    assert invoke(app, *args)["result"] == 10
    (app / "lib.vive").write_text("""namespace blue for Count
private finish(take c:Count)
  drop(c)
namespace
fn close(take c:Count)
  c.finish()?
""")
    invoke(app, error="Pass 'move c'")

    # A bare type parameter offers a method on every receiver, even when
    # another provider uses a closed type.
    generic = "namespace fallback for T\nfn step<T>(c:T) -> :word = 31\nnamespace\n"
    probe = package(work, "fallback", generic + "fn stage(x:word) -> n:word = x.step()?\n", "counted")
    assert invoke(probe, *args)["result"] == 31
    (probe / "lib.vive").write_text(generic + source)
    invoke(probe, error="ambiguous method 'step'")


def qualified_receivers(work):
    service = package(work, "measures", """type Count = word
namespace grade for Count
fn score(n:Count) -> :word = n +% 1
""")
    body = "fn value(n:word) -> :word = n.score()?\n"
    imports = "import measures as left\nimport measures as right\n"
    app = package(work, "graded", imports + body, "measures")
    for p in (service, app):
        with (p / "vive.toml").open("a") as f:
            f.write(f'[[module]]\nname="{p.name}"\ncore=["lib.vive"]\n')
    assert invoke(app, "run", "--entry", "graded.value", "--inputs", "7")["result"] == 8
    (app / "lib.vive").write_text(body)
    invoke(app, error="S_IMPORT")
    (app / "lib.vive").write_text(imports + body)
    provider = service / "lib.vive"
    provider.write_text(provider.read_text().replace("fn score(", "private fn score("))
    invoke(app, error="S_IMPORT")


def projected_inputs(work):
    source = "struct Limits start spare:word\nfn read_limits() -> row:Limits = Limits(3, 9)\n"
    lib = package(work, "limits", source)
    app = package(work, "rates", """fn charge(start:word, rate:word=2) -> n:word = start * rate
fn total(rate:word) -> n:word
  limits := read_limits()?
  first := charge(..limits)?
  return first + charge(..limits, rate: rate)?
""", "limits")
    args = ("run", "--entry", "total", "--inputs", "7")
    assert invoke(app, *args)["result"] == 27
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
    run(opened_calls, explicit_selections, packed_diamond, receiver_calls, receiver_namespaces,
        qualified_receivers, projected_inputs, conversion_input)
