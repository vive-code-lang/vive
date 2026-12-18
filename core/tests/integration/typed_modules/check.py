"""Run generic place contracts in ordinary modules through both backends."""
import ctypes
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
CORE = HERE.parents[2]
BIN = CORE / '.lake/build/bin'
SOURCE = HERE / 'store.vive'


def indexed_imports(work):
    (work / 'workers.vive').write_text(''.join(
        f"pub proc {name} in x:word y ok x:word y:word err -\n  add y x {offset}\n  return ok\nend\n"
        for name, offset in [('plus', 7), ('more', 11)]))
    caller = work / 'dispatch.vive'
    caller.write_text("""import workers (plus, more)
pub proc dispatch_call in plus:word more ok plus:word more:word err -
  dispatch plus in plus more with plus more -> more failed missed
more:
  return ok
failed:
  return err
missed:
  set more 80
  return ok
end
pub proc dispatch_tail in plus:word more ok plus:word more:word err -
  taildispatch plus in more plus -> more
more:
  set more 90
  return ok
end
""")
    run_native_and_reference(work, caller, 'dispatch_call', [(0, 7), (1, 12), (2, 80)])
    run_native_and_reference(work, caller, 'dispatch_tail', [(0, 11), (1, 8), (2, 90)])


def lexical_imports(work):
    util = work / 'util'
    util.mkdir()
    (util / "steps.vive").write_text("""module util /* qualifier */ . steps
fn add(left:word /* ) */
`val`:word
):word
  return left +% `val`
signature Base(
  x:word)
pub fn next(
  ..Base
) -> y:word => add(x,
                   1)
""")
    caller = work / 'step.vive'
    caller.write_text("import util.steps as s\npub fn increment(x:word):word => s.next(x)\n")
    run_native_and_reference(work, caller, 'increment', [(4, 5)])
    report = subprocess.check_output([BIN / 'vive', 'coverage', util / 'steps.vive', 'add'])
    row, = json.loads(report)['exports']
    assert row['location'].endswith('steps.vive:2'), row
    assert row['proofs']['sourceProgram']['status'] == 'proved', row

    (util / 'bits.vive').write_text("module util.bits\npub fn flip(x:word):word => x == 0\n")
    (util / 'flag.vive').write_text("module util.flag\nimport util.bits\npub fn set():word => bits.flip(0)\n")
    caller.write_text("""module step
import util.flag
fn enabled():word => flag.set()
pub fn plus(x:word):word => enabled() +% x
""")
    run_native_and_reference(work, caller, 'plus', [(4, 5)])

    app = HERE / 'consumer.vive'
    observed = subprocess.check_output([BIN / 'vive', 'run', app, 'exercise', '3'])
    assert json.loads(observed) == {'status':'ok','result':126}
    report = subprocess.check_output([BIN / 'vive', 'coverage', app, 'exercise'])
    proof = json.loads(report)['exports'][0]['proofs']['sourceFramed']
    assert proof['status'] == 'proved', proof
    table = HERE / 'std_map.vive'
    run_native_and_reference(work, table, 'copy', [(83, 83)])
    output = work / "relocated.vive"
    subprocess.run([CORE.parent / "surface/vive", "emit-core-export", table,
                    "--entry", "run", "--output", output], check=True)
    moved = subprocess.check_output([BIN / "vive", "run", output, "run", "83"])
    assert json.loads(moved) == {"status":"ok","result":83}
    capture = work / 'query.vir'
    subprocess.run([BIN / 'vive', 'opt', 'repro', table, 'run', '--out', capture], check=True)
    restored = subprocess.check_output([BIN / 'vive', 'opt', 'replay', capture,
                                        'run', '--emit', 'reference', '--', '83'])
    assert json.loads(restored) == {'status':'ok','result':83}


def typed_worker_origins(work):
    (work / "middle.vive").write_text("""fn right(x:word):word => x +% 2
pub fragment Join(syntax callback, place input)
  let a b:word
  invoke parallel right(input, a) | callback(input, b)?
  return a +% b
pub fragment Local(place input)
  let a b c:word
  right := fn(n:word):word => n +% 8
  invoke right(input,a)?
  invoke parallel right(a,b) | right(a,c)?
  return b +% c
""")
    (work / "firm<%3C>.vive").write_text("""import middle
method operation<T> in x:word y?:word ok = y err =
fn right(x:word):word => x +% 1
extern c threadsafe fn trusted(x:word):word = increment
pub family Both Key callback
  pub fn leaf(x:word):word !{spawn}
    invoke parallel trusted(x,a) | callback(x,b)?
    return a +% b
  bind operation<Key> callback
  pub fn picked(x:word):word => operation<Key>(x)
  pub fn paired(x:word):word !{spawn}
    invoke parallel right(x,a) | callback(x,b)?
    return a +% b
  pub fn serial(x:word):word
    invoke right(x,a)?
    invoke callback(x,b)?
    return a +% b
  pub fn crossed(x:word):word !{spawn}
    expand middle.Join(right,x)
  pub fn shadowed(x:word):word !{spawn}
    expand middle.Local(x)
  pub proc indexed in x:word y ok x:word y:word err -
    dispatch x in callback right callback with x y -> done failed missed
  done:
    return ok
  failed:
    return err
  missed:
    set y 999
    return ok
  end
""")
    (work / "ordered.vive").write_text("""import "firm<%3C>.vive" as firm (Both)
method operation<T> in x:word y?:word ok = y err =
fn right(x:word):word => x +% 17
pub record Box data:word derive copy forget
instantiate Both Box right
""")
    client = work / "ordered.vive"
    for entry, expected in [("paired", 102), ("crossed", 87), ("serial", 102), ("shadowed", 116)]:
        run_native_and_reference(work, client, entry, [(42, expected)])
    for entry in ("paired", "crossed", "serial", "leaf", "shadowed"):
        report = subprocess.check_output([BIN / "vive", "coverage", client, entry])
        proof = json.loads(report)["exports"][0]["proofs"]["sourceFramed"]
        assert proof["status"] == "proved", proof["firstUnsupported"]
    run_native_and_reference(work, client, "indexed", [(0, 17), (1, 2), (2, 19), (3, 999)])
    run_native_and_reference(work, client, "picked", [(42, 59)])


def fixed_record_and_generic(work):
    source = work / "point.vive"
    source.write_text("""record T n:u16 derive copy forget
type Point = T
signature Echo(take x:T) -> x ! x
fn echo<T:key>:Echo
  return x
fn middle() => echo<word>(.(65535))
record Sample<X> point:T value:X derive copy forget
variant Reading = Here point:T | Missing derive copy forget
type View<X> = &Sample<X>
type Fixed = Sample<T>
type Points = Point[2]
fn clone(p:T):T => p
fn unwrap<X>(item:Sample<X>):X => item.value
domain N = u16
type Limits = N[1]
fn bump<N:integer>(edit n:u16, step:N)
  limits:Limits := [65535]
  n = n +% u16(word(limits[0] +% 1) + word(step))
fn score<T:integer>(sample(..):View<T>):word
  fixed:Fixed := Sample(.(65535), .(point.n))
  first := unwrap(fixed)
  rows:Points := [clone(.(first.n)), fixed.point]
  bump<word>(edit rows[1].n, 1)
  xs := rows[..]
  event := Reading.Here(xs[0])
  wide := fn(x:T):T => x +% 1
  match event
    Here(p) => return word(p.n +% 1) + word(rows[1].n) + word(wide(value))
    Missing => return 0
fn read<T:integer>(row(..):Point, extra:T):word
  sample := Sample<T>(.(n), extra)
  return score<T>(&sample)
pub fn fixed_row(seed:word):word => read<word>(middle(), seed)
""")
    run_native_and_reference(work, source, "fixed_row", [(9, 10), (65535, 65536)])
    result = subprocess.check_output([BIN / "vive", "coverage", source, "fixed_row"])
    row, = json.loads(result)["exports"]
    for claim in ("sourceProgram", "sourceFramed", "sourceResidentEdit"):
        assert row["proofs"][claim]["status"] == "proved", row["proofs"][claim]


def typed_linked_names(work):
    (work / "firm.vive").write_text("""type Secret = u16
domain PrivateByte = u8
pub type Mark = PrivateByte
pub fn mark():Mark => PrivateByte(3)
pub fn size<I:float>(v:Mark):word => sizeof<I>()
record Inner raw:word derive copy forget
pub fn issue(x:word):Inner => Inner(x)
pub fragment Measure(place dst)
  dst = sizeof<Inner>()
pub fn read(obj:&Inner):word => obj.raw
pub record Elem repr C raw:word derive copy forget
pub fn inc(x:word):word => x +% 1
""")
    client = work / "linked.vive"
    client.write_text("""import firm
pub record module_12_firm_2e_vive_Elem repr C raw:u8 derive copy forget
fn module_12_firm_2e_vive_inc(x:word):word => x +% 9
pub fn combine(a:&firm.Elem, b:&module_12_firm_2e_vive_Elem):word
  return firm.inc(a.raw) +% module_12_firm_2e_vive_inc(word(b.raw))
pub fn linked(x:word):word
  a := firm.Elem(x)
  b := module_12_firm_2e_vive_Elem(u8.from_bits(x))
  return combine(&a, &b)
""")
    def roundtrip(entry, expected, standalone=False):
        run_native_and_reference(work, client, entry, [(257, expected)])
        copy = work / "rendered.vive"
        subprocess.run([BIN / "surfaceCompiler", "emit-core-export", client, "--entry", entry, "-o", copy], check=True)
        if standalone:
            client.unlink()
        assert json.loads(subprocess.check_output([BIN / "vive", "run", copy, entry, "257"]))["result"] == expected

    roundtrip("linked", 268)
    client.write_text(client.read_text().replace("combine(&a, &b)", "combine(&b, &a)"))
    mismatch = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
    assert mismatch.returncode == 1 and "firm.Elem" in mismatch.stderr and "module_12_firm_2e_vive_Elem" in mismatch.stderr
    client.write_text("""import firm
pub fn received(x:word):word
  obj := firm.issue(x)
  return firm.read(&obj)
""")
    roundtrip("received", 257)
    client.write_text("""import firm (Measure)
pub fn measured(x:word):word
  size := x
  expand Measure(size)
  return size
""")
    roundtrip("measured", 8)
    client.write_text("""import firm
pub fn selected(x:word):word
  a := firm.mark()
  return x +% firm.size<f32>(a +% a)
""")
    roundtrip("selected", 261, standalone=True)
    secret = "module_12_firm_2e_vive_Secret"
    for name in (secret, f"`#{secret}`", f"`#\\`{secret}`"):
        client.write_text(f"import firm\npub fn score(x:word):word => word({name}.from_bits(x))\n")
        error = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
        assert error.returncode == 1, error

    provider = work / "firm.vive"
    provider.write_text("pub fn read(n:Count):word => word(n)\n")
    client.write_text("""import firm
pub type Count = u16
pub fn counted(n:word):word => firm.read(Count(n))
""")
    missing = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
    assert missing.returncode == 1 and "'Count'" in missing.stderr, missing
    provider.write_text("import linked (Count)\n" + provider.read_text())
    roundtrip("counted", 257)

    provider.write_text("pub type Index = u16\npub signature Read(xs:Index[]):word\n")
    client.write_text("""import firm as q
type Index = u8
fn read:q.Read => word(xs[0])
pub fn sliced_index(n:word):word
  values:q.Index[2] := [q.Index(n), 3]
  return read(values[0..2])
""")
    roundtrip("sliced_index", 257)
    provider.write_text(provider.read_text().replace("Index[]", "q.Index[]"))
    missing = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
    assert missing.returncode == 1 and "'q.Index'" in missing.stderr, missing


def typed_path_scopes(work):
    for name, delta, field in [("low", 2, "a"), ("high", 7, "b")]:
        # The bridge and high share h for low. The caller uses h for high.
        imports = "import low as h\n" if name == "high" else ""
        (work / f"{name}.vive").write_text(f"""module {name}
{imports}pub record Cell {field}:word derive copy forget
places built:Cell
pub fn make(x:word) -> out:Cell
  let built
  built = Cell(x +% {delta})
  return built
fn secret() -> out:word
  return 8
""")
    (work / "bridge.vive").write_text("pub import low as h (Cell as Item, make as get)\n")
    source = r"""import/* selected exports */bridge (
  Item, // a type
  get as left
), "h\u{69}gh.vive" as h
pub fn choose(x:word) -> result:word
  first:Item := left(x)
  next := h.make(first.a)
  return next.b +% min(8, 5)
"""
    app = work / "client.vive"
    app.write_text(source)
    run_native_and_reference(work, app, "choose", [(1, 15)])
    frame = work / "fields.vive"
    frame.write_text("""import bridge (get)
frame Slots dispose:vacant via:vacant get:vacant
proc write in %Slots.empty x:word ok get x err x
  set get x
  return ok
end
pub proc fields in x:word out?:word ok = out err =
  locals a:word b:word
  call write a b out x ?
  return ok
end
""")
    run_native_and_reference(work, frame, "fields", [(19, 19)])
    with (work / "high.vive").open("a") as provider:
        provider.write("pub fn min(a b:word) -> out:word\n  return a\n")
    observed = subprocess.check_output([BIN / "vive", "run", app, "choose", "1"])
    assert json.loads(observed) == {"status": "ok", "result": 15}
    app.write_text("import bridge (get)\nimport proc get\n"
                   "pub fn amount(i:word):word\n  c := get(i)\n  return c.a\n")
    run_native_and_reference(work, app, "amount", [(1, 3)])
    (work / "probe.vive").write_text("import proc get\nfn get(i:word):word => 13\n")
    for row, error in [
        ("import bridge, high (make as get)\nimport proc get", "client.vive:2:1: S_IMPORT: 'import proc get' conflicts"),
        ("import bridge\nimport proc get\ntype get = word", "'import proc get' conflicts"),
        ("import probe\npub fn get(i:word):word => 29", "probe.vive:1:1: S_IMPORT: 'import proc get' conflicts"),
        ("import bridge (make)", "does not export 'make'"),
        ("import low (secret)", "does not export 'secret'"),
        ("import low, high as low", "duplicate import qualifier 'low'"),
        ("import low (make), high (make)", "duplicate import selection 'make'"),
        ("pub import low (make as u8)", "primitive numeric conversion"),
        (r'import "h\x69gh.vive" as h', "expected a quoted file path"),
    ]:
        app.write_text(row + "\n")
        result = subprocess.run([BIN / "vive", "check", app], capture_output=True, text=True)
        assert result.returncode == 1 and error in result.stderr, result
    with (work / "low.vive").open("a") as provider:
        provider.write("pub method build<T>(x:word out?:T) ok = out err =\nbind build<Cell> make\n")
    with (work / "high.vive").open("a") as provider:
        provider.write("bind h.build<Cell> make\n")
    app.write_text("""import bridge (Item), low (build), high as h
places supplied taken:Item second:h.Cell
pub fn select_item(x:word):word
  let cells:slots<Item>
  slots.init cells 1 ?
  using cells
  invoke build x supplied ?
  slots.put cells 0 supplied ?
  slots.take cells 0 taken ?
  second := build(taken.a)
  return second.b
""")
    run_native_and_reference(work, app, "select_item", [(33, 42)])
    report = subprocess.check_output([BIN / "vive", "coverage", app, "select_item"])
    proof = json.loads(report)["exports"][0]["proofs"]["sourceFramed"]
    assert proof["status"] == "proved", proof

    (work / "schema.vive").write_text("""pub host Row extent:word
pub fragment Read(place dst, place src)
  field dst src Row.extent
""")
    app.write_text("""import schema as s (Row as Item, Read)
bytefields Row 8 id:u8@0
pub proc first in rows:slice<Item> value?:word ok = value err =
  locals row:Item
  get row rows 0 ?
  field value row s.Row.extent
  return ok
end
pub fn amount(val row:Item) -> value:word
  expand Read(value, row)
  return
""")
    subprocess.run([BIN / "vive", "check", app], check=True, capture_output=True)
    reply = subprocess.check_output([BIN / "vive", "run", app, "amount", '{"extent":3}'])
    assert json.loads(reply)["result"] == 3
    report = subprocess.check_output([BIN / "vive", "coverage", app, "amount"])
    proof = json.loads(report)["exports"][0]["proofs"]["sourceFramed"]
    assert proof["status"] == "proved", proof


def typed_template_paths(work):
    (work / "inputs.vive").write_text("""pub signature Read(n:word)
pub family Read name
  pub record name value:word derive copy forget
pub fragment AddDefault(place item)
  expand Add(item, Default)
pub fragment Add(place item, syntax operation)
  expand Send(operation, item)
fragment Send(syntax apply, place item)
  expand apply item
fragment Default(place item)
  item +%= 2
""")
    (work / "reader.vive").write_text("""pub import inputs (Read as Options)
pub signature Params ..Options
namespace rows
  instantiate inputs.Read(Box)
fragment Send(place item)
  item +%= 8
pub fn read(..Params) -> result:Box
  count := n
  expand inputs.AddDefault(count)
  expand inputs.Add(count, Send)
  return Box(count)
""")
    (work / "client.vive").write_text("""import reader (Options as Params, Box)
instantiate reader.Options(Local)
pub fn answer(..Params) -> result:word
  data:Box := reader.read(n)
  x := Local(data.value)
  return x.value
""")
    client = work / "client.vive"
    run_native_and_reference(work, client, "answer", [(4, 14)])
    conflict = work / "collision.vive"
    conflict.write_text(client.read_text() + "signature Params(own:word)\n")
    result = subprocess.run([BIN / "vive", "check", conflict], capture_output=True, text=True)
    assert result.returncode == 1 and "selection 'Params' conflicts with a local declaration" in result.stderr, result
    # Deleting the provider's helper cannot expose the client's Send.
    owner = work / "inputs.vive"
    owner.write_text(owner.read_text().replace("fragment Send(", "fragment Other("))
    result = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
    assert result.returncode == 1 and "unknown declaration family 'Send'" in result.stderr, result


def typed_helper_paths(work):
    provider = work / "provider.vive"
    provider.write_text("""fn step(n:word) -> result:word
  return n +% 2
pub fragment AddDefault(place item)
  expand Add(item, step)
pub fragment Add(place item, syntax worker)
  expand Both(item, worker)
pub record Mark n:word derive copy forget
fragment Both(place dst, syntax f) local cell
  cell := Mark(dst)
  dst = step(f(cell.n))
pub family Snap
  fn keep(x:word):word => x
  pub fn read(x:word):word => keep(x)
""")
    (work / "bridge.vive").write_text("pub import provider (Add as Go, AddDefault as GoDefault, Snap)\n")
    client = work / "client.vive"
    client.write_text("""import bridge (Go, GoDefault)
record Mark other:word derive copy forget
namespace snap
  instantiate bridge.Snap
fn step(n:word) -> result:word
  return n +% 8
pub fn score(n:word) -> answer:word
  x := snap_read(n)
  expand GoDefault(x)
  expand Go(x, step)
  return x
""")
    run_native_and_reference(work, client, "score", [(4, 18)])
    provider.write_text(provider.read_text().replace("fn step(", "fn other("))
    error = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
    assert error.returncode == 1 and "'step' is not in the template" in error.stderr, error


def typed_argument_origins(work):
    provider = work / "firm.vive"
    provider.write_text("""methods step as read
pub type Unit = u8
pub record Mark<T> n:T derive copy forget
fn step<T>(item:Mark<T>) -> out:T
  return item.n
pub fragment Read(place dst, syntax Arg) local cell
  cell:Mark<Arg> := Mark<Arg>(dst)
  dst = step<Arg>(cell)
  dst = cell.read<Arg>()
  dst = dst +% word(Unit.from_bits(dst))
pub family Declare Arg
  fn item<Unit>(x:Mark<Unit>):Unit => x.n
  signature: x:Mark<Arg>
  signature Marked x
  pub signature Visible ..Marked
  fn first(..Marked):Arg => item<Arg>(x)
  pub fn extract(..Visible):Arg => first(x)
""")
    client = work / "mix.vive"
    client.write_text("""import firm (Read)
type Unit = word
type ClientWord = word
pub record Mark<T> other:T derive copy forget
instantiate firm.Declare Unit
pub fn mix(x:word):word
  n := x
  expand Read(n, Unit)
  return extract(firm.Mark<Unit>(n))
""")
    run_native_and_reference(work, client, "mix", [(258, 260)])
    source = provider.read_text()
    for site in ("cell:Mark<Arg>", "step<Arg>", "x:Mark<Arg>"):
        provider.write_text(source.replace(site, site.replace("Arg", "ClientWord")))
        error = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
        assert error.returncode == 1 and "'ClientWord'" in error.stderr and "defining scope" in error.stderr, error


def typed_alias_layout(work):
    client = work / "alias.vive"
    client.write_text("""record T value:word derive copy forget
record Row<X,Tag> child:X derive copy forget
type Fixed<U> = Row<T,U>
type Alias<T> = Fixed<T>
pub fn read(n:word):word
  x := T(n)
  row := Alias<word>(x)
  return row.child.value
""")
    run_native_and_reference(work, client, "read", [(42, 42)])
    report = subprocess.check_output([BIN / "vive", "coverage", client, "read"])
    proofs = json.loads(report)["exports"][0]["proofs"]
    assert proofs.get("sourceFramed", {}).get("status") == "proved", proofs["sourceProgram"]

    provider = work / "sensor.vive"
    provider.write_text("""pub type Reading = Row
pub opaque record Row open in alias.vive value:u16 derive copy forget
pub fn make(n:word):Reading => Row(u16(n))
""")
    client.write_text("""import sensor (Reading, make)
pub fn read(n:word):word
  row:Reading := make(n)
  return word(row.value)
""")
    run_native_and_reference(work, client, "read", [(257, 257)])
    provider.write_text(provider.read_text().replace(" open in alias.vive", ""))
    denied = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
    assert denied.returncode == 1 and "private to its module" in denied.stderr, denied


def typed_generated_fields(work):
    provider = work / "firm.vive"
    provider.write_text("""pub type Unit = u16
pub record Mark<T> n:T derive copy forget
pub family Rows Elem
  pub record Row<Incoming>
    source:Unit
    reply:Mark<Elem>
    value:Incoming
    derive copy forget
  pub type Incoming = Unit
""")
    client = work / "sum_pair.vive"
    client.write_text("""import firm (Rows)
type Unit = u8
pub record Mark<T> other:T derive copy forget
instantiate Rows Unit
pub fn sum_pair(x:word):word
  pair := Row<word>(firm.Unit.from_bits(x), firm.Mark<Unit>(Unit.from_bits(x)), x)
  return word(pair.source) +% word(pair.reply.n) +% word(Incoming.from_bits(pair.value))
""")
    run_native_and_reference(work, client, "sum_pair", [(257, 515)])
    provider.write_text(provider.read_text().replace("pub type Unit = u16\n", ""))
    error = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
    assert error.returncode == 1 and "'Unit' is not in the template" in error.stderr, error


def typed_closure_scopes(work):
    provider = work / "firm.vive"
    provider.write_text("""interface Read
  fn get(self:&Self) -> value:u8
fn adjust(n:&word):word => 5
pub family Declare
  pub interface Read
    fn get(self:&Self) -> value:word
  impl Read for word
    get = adjust
  pub fn own(x:word):word
    using task:Read := fn
      return x
    return task.get()
pub fragment Observe(place dst) local task
  using task:Read := fn
    return u8.from_bits(dst)
  dst = word(task.get())
""")
    client = work / "read.vive"
    client.write_text("""import firm (Declare, Observe)
instantiate Declare
fn adjust(n:&word):word => 9
pub fn exercise(x:word):word
  value := x
  expand Observe(value)
  return value +% own(x) +% Read.get(&x)
""")
    run_native_and_reference(work, client, "exercise", [(257, 263)])
    source = provider.read_text()
    for site, message in [
        ("interface Read", "unknown interface 'Read'"),
        ("fn adjust", "'adjust' is not in the template"),
    ]:
        provider.write_text(source.replace(site, site + "Other", 1))
        error = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
        assert error.returncode == 1 and message in error.stderr, error


def generated_protocols(work):
    # Box and Bound are caller names. Each interface literal belongs to firm.
    (work / "firm.vive").write_text("""pub interface Read<Tag>(self:&Self)
  fn get():Tag
interface Hidden<Tag>(self:&Self)
  fn get():Tag
pub family Bind Key Open
  pub dynamic Open = Hidden<word>
  pub record Key repr C value:word derive copy forget
  impl Read<word> for Key
    get = valueOf
  impl Hidden<word> for Key
    get = valueOf
  fn valueOf(self:&Key):word => self.value
  pub variant Choice
    Item row:Key
    Other row:Key
  impl Hidden<word> for Choice
  pub fn hidden_alt(r:&Choice):word => Hidden.get(r)
""")
    (work / "model.vive").write_text("""import firm (Bind)
interface Read<Tag>(self:&Self)
  fn get():u8
interface Hidden<Tag>(self:&Self)
  fn get():u8
instantiate Bind Box Bound
""")
    client = work / "consumer.vive"
    client.write_text("""import firm (Read as Original)
import model (Box, Bound, Choice, hidden_alt)
pub fn generated(x:word):word
  r := Box(x)
  using alt:Choice := Item(Box(x))
  return Original.get(&r) + hidden_alt(&alt)
pub fn indirect(row:&Bound):word => row.get()
""")
    run_native_and_reference(work, client, "generated", [(256, 512)])
    subprocess.run([BIN / "nativeC", "export-vtable", client, "Bound", "Box", "vive_table", work], check=True)
    client.write_text("import firm (Hidden)\n")
    error = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
    assert error.returncode == 1 and "does not export 'Hidden'" in error.stderr, error


def typed_instance_scopes(work):
    (work / "firm.vive").write_text("""pub record Mark old:word derive copy forget
fn bump(n:word):word => n +% 1
pub family Declare
  pub fn score(x:Mark):word => bump(x.fresh)
  fn bump(n:word):word => n +% 9
  pub record Mark fresh:word derive copy forget
pub fragment Read(place dst) local cell
  cell := Mark(dst)
  dst = bump(cell.old)
""")
    client = work / "client.vive"
    client.write_text("""import firm (Declare, Read)
instantiate Declare
pub fn total(x:word):word
  value := x
  expand Read(value)
  return score(Mark(value))
""")
    run_native_and_reference(work, client, "total", [(42, 52)])


def typed_interface_paths(work):
    (work / "firm.vive").write_text("""pub type Unit = u8
pub type Tag = u16
pub record Mark<T> n:T derive copy forget
pub family Build Arg
  pub record Row n:Arg derive copy forget
  pub interface Exact<Tag>(self:&Self, x:Mark<Arg>)
    fn run(y:Tag, z:Unit):Arg
  impl Exact<Unit> for Row
    run = first
  fn first(self:&Row, x:Mark<Arg>, y z:Unit):Arg => x.n + word(y) + word(z)
""")
    client = work / "client.vive"
    client.write_text("""import firm
type Unit = word
type Tag = u32
pub record Mark<T> other:T derive copy forget
instantiate firm.Build Unit
pub fn probe(n:word):word
  r := Row(n)
  return Exact.run(&r, firm.Mark<Unit>(n), u8(2), u8(3))
""")
    run_native_and_reference(work, client, "probe", [(256, 261)])


def typed_receivers(work):
    (work / "box.vive").write_text("""pub record Box value:word derive copy forget
pub fn Box_read(row:Box) -> n:word
  return row.value
fn Box_secret(row:Box) -> n:word
  return 72
""")
    (work / "bridge.vive").write_text("""pub import box (Box as Item)
""")
    source = """import bridge (Item as Cell)
type MyCell = Cell
fn Cell_read(row:Cell) -> n:word
  return 17
pub fn receiver(x:word) -> n:word
  row:MyCell := Cell(x)
  return row.read()
"""
    app = work / "receiver.vive"
    app.write_text(source)
    run_native_and_reference(work, app, "receiver", [(7, 7)])
    app.write_text(source.replace("row.read()", "row.secret()"))
    error = subprocess.run([BIN / "vive", "check", app], capture_output=True, text=True)
    assert error.returncode == 1 and "no method 'secret'" in error.stderr, error
    app.write_text("methods Cell_read as read\n" + source)
    observed = subprocess.check_output([BIN / "vive", "run", app, "receiver", "7"])
    assert json.loads(observed) == {"status": "ok", "result": 17}


def typed_catalogs(work):
    (work / "book.vive").write_text("""codes Private = A=9
pub codes Public columns tag:u8<Private>
  B A
pub table Price
  columns unit:f32 group:u16
  1.25 9
  3.0 17
pub static table Steps =
  static for name tag in Public
    (name, tag)
""")
    (work / "bridge.vive").write_text("pub import book (Public as Book, Price as Cost, Steps)\n")
    app = work / "client.vive"
    app.write_text("""import bridge (Book as Catalog, Cost, Steps)
codes Private = A=5
pub fn price(index:word): word
  total := Catalog::B.tag
  static for name tag in Steps
    total += tag
  return Private::A + total + Cost::group[index]
""")
    run_native_and_reference(work, app, "price", [(0, 32), (1, 40)])


def value_imports(work):
    for name, increment in [('alpha', 2), ('beta', 7)]:
        (work / f'{name}.vive').write_text(f"""module {name}
pub fn value(x:word):word => x +% {increment}
fn hidden(x:word):word => x
""")
    (work / 'bridge.vive').write_text('pub import alpha (value)\n')
    app = work / 'caller.vive'
    app.write_text("""import bridge (value), alpha, "beta.vive" as right
pub fn mixed(x:word):word => value(x) +% alpha.value(x) *% 10 +% right.value(x)
""")
    output = work / 'moved' / 'caller.vive'
    output.parent.mkdir()
    subprocess.run([CORE.parent / 'surface/vive', 'emit-core-export', app,
                    '--entry', 'mixed', '--output', output], check=True)
    run_native_and_reference(work, output, 'mixed', [(3, 65)])

    # The UTF-8 wrapper and its imported worker have the same member name.
    app.write_text("""module mixed
import std.utf8 as text, std.byte_order (byte_equal)
pub fn utf8_validate(src:bytes):word
  if try invoke text.utf8_validate(src, valid, error) return 1
  return 0
pub fn same(a b:bytes):word => utf8_validate(a) != 0 && byte_equal(a, b) != 0
pub fn present(x:word):word => same("é", "é") +% x
""")
    run_native_and_reference(work, app, 'present', [(4, 5)])
    subprocess.run([CORE.parent / 'surface/vive', 'emit-core-exports', app,
                    '--entry', 'present', '--output-dir', work / 'joint'], check=True)
    shared = work / 'joint_client.vive'
    imports = ['import std.utf8', 'pub import "joint/0-present.vive" as exported (present)']
    for order in (imports, imports[::-1]):
        shared.write_text('\n'.join(order) + '\n')
        result = subprocess.check_output([BIN / 'vive', 'run', shared, 'present', '4'])
        assert json.loads(result) == {'status':'ok','result':5}
    capture = work / 'mixed.vir'
    subprocess.run([BIN / 'vive', 'opt', 'repro', app, 'present', '--out', capture], check=True)
    app.unlink()
    restored = subprocess.check_output([BIN / 'vive', 'opt', 'replay', capture,
                                        'present', '--emit', 'reference', '--', '4'])
    assert json.loads(restored) == {'status':'ok','result':5}

    # Store the same owning result from either factory and settle it in the caller.
    for name in ('first', 'second'):
        (work / f'{name}.vive').write_text("""import std.owned_vector (Vector, vector_init)
import std.result (Result)
pub fn create() -> outcome:Result<Vector<word>,word>
  if try invoke vector_init<word>(vec, 4)
    return Ok(move vec)
  return Err(0)
""")
    app.write_text("""import first, second
import std.owned_vector (Vector)
import std.result (Result)
pub fn stored(x:word):word
  let pending:Result<Vector<word>,word>
  if x == 0
    invoke first.create pending ?
  else
    invoke second.create pending ?
  match pending
    Err(e) => return e
    Ok(vec) =>
      drop vec
      return x +% 1
""")
    run_native_and_reference(work, app, 'stored', [(0, 1), (7, 8)])

    for alias in ('left', 'right'):
        app.write_text(f"""import alpha as left, beta as right
pub fn mixed(x:word):word => {alias}.hidden(x)
""")
        refused = subprocess.run([BIN / 'vive', 'check', app], capture_output=True, text=True)
        assert refused.returncode == 1 and f"'{alias}.hidden'" in refused.stderr, refused.stderr


def imported_marker_names(work):
    (work / 'provider.vive').write_text("""module provider
pub type fresh = word
pub type root = word
pub type vacant = word
pub signature Keep(item:array<vacant,2>, pending:vacant) ok(=,pending:vacant) err(=)
""")
    app = work / 'carry.vive'
    app.write_text("""import provider (fresh, root, vacant, Keep)
import std.publication
import std.transaction
record Row payload:vacant
proc keep:Keep
  return
proc untouched in item:array<vacant,2> pending:vacant ok = pending:vacant err =
  call keep item pending ?
  return ok
end
proc carry in x:fresh y:root @txn:fresh @pub:root ok x:fresh y:root @txn:fresh @pub:root err =
  return ok
end
""")
    subprocess.run([BIN / 'vive', 'check', app], check=True)


def relayed_fields(work):
    (work / 'packet.vive').write_text("""pub bytefields Packet 8 marker:u16le@1 tag:u8@4
pub fragment Stage(place data, syntax next, syntax target)
  static for field in [marker]
    expand next(data,Packet.{field},Packet.{target})
""")
    app, saved = work / 'mark.vive', work / 'saved-mark.vive'
    source = """import packet (Stage)
fragment Put(place data, syntax first, syntax second)
  static for tag in [unused]
    bytes.write data first 513 ?
    bytes.write data second 45 ?
pub fn put(edit data:mutbytes):word
  expand Stage(data,Put,TARGET)
  return 1
"""
    for actual, expected in [
        ('tag', dict(status='err', result=None, mutableBytes=[[255, 1, 2]])),
        ('marker', dict(status='ok', result=1, mutableBytes=[[255, 45, 0]])),
    ]:
        app.write_text(source.replace('TARGET', actual))
        subprocess.run([BIN / 'surfaceCompiler', 'emit-core-export', app, '--entry', 'put',
                        '--export-name', 'put', '-o', saved], check=True)
        for path in (app, saved):
            reply = subprocess.check_output([BIN / 'vive', 'run', path, 'put', 'hex:ffffff'])
            assert json.loads(reply) == expected, reply


def field_markers(work):
    source = work / 'fields.vive'
    source.write_text("""record Cell<T> else:T derive copy forget
fn lend<T>(page:&Cell<T>) -> item:&T@page
  item = &page.else
pub fn updated(x:word):word
  page := Cell(Cell(x))
  old := page.else.else
  page.else.else = x +% 1
  item := lend(&page)
  return old +% item.else
pub proc copied in val x:word result?:word ok = result err =
  locals p:Cell<word> q:Cell<word>
  pack p x
  add p.else p.else 1
  read.place q p else failed
  set result q.else
  return ok
failed:
  return err
end
""")
    run_native_and_reference(work, source, 'updated', [(4, 9), (2**64 - 1, 2**64 - 1)])
    run_native_and_reference(work, source, 'copied', [(4, 5)])


def selected_providers(work):
    surface = CORE.parent / 'surface/vive'
    selected = work / 'selected.vive'
    selected.write_bytes((HERE / 'selected.vive').read_bytes())
    provider = work / 'refusal #1.vive'
    provider.write_bytes((HERE / 'refuse.vive').read_bytes())
    refused = work / 'alternate.vive'
    refused.write_text(selected.read_text().replace('std.utf8', '"refusal #1.vive" as refused'))
    for client, answer in [(selected, 1), (refused, 0)]:
        run = [surface, 'run', client, '--entry', 'valid', '--inputs', '["hex:c3a9"]']
        assert json.loads(subprocess.check_output(run))['result'] == answer

    # Local imports fix the two calls even when their providers share a name.
    (work / 'left.vive').write_text('pub import selected (present)\n')
    (work / 'right.vive').write_text('pub import alternate (present)\n')
    app = work / 'joint.vive'
    for order in ('left, right', 'right, left'):
        app.write_text(f'import {order}\npub fn both(x:word):word => left.present(x) *% 10 +% right.present(x)\n')
        run_native_and_reference(work, app, 'both', [(4, 54)])

    moved = work / 'moved' / 'explicit.vive'
    moved.parent.mkdir(exist_ok=True)
    subprocess.run([surface, 'emit-core-export', refused, '--entry', 'present',
                    '--export-name', 'selected', '--output', moved], check=True)
    run_native_and_reference(work, moved, 'selected', [(4, 4)])
    elsewhere = subprocess.check_output([BIN / 'vive', 'run', moved, 'selected', '4'],
                                        env=dict(os.environ, VIVE_LIBRARY_ROOT=str(work)))
    assert json.loads(elsewhere) == {'status':'ok','result':4}
    capture = work / 'selected.vir'
    subprocess.run([BIN / 'vive', 'opt', 'repro', moved, 'selected', '--out', capture], check=True)
    provider.unlink()
    missing = subprocess.run([BIN / 'vive', 'check', refused], capture_output=True, text=True)
    assert missing.returncode and provider.name in missing.stderr, missing.stderr
    replay = subprocess.check_output([BIN / 'vive', 'opt', 'replay', capture,
                                      'selected', '--emit', 'reference', '--', '4'])
    assert json.loads(replay) == {'status':'ok','result':4}


def run_native_and_reference(work, source, entry, cases):
    c = work / (entry + '.c')
    c.write_bytes(subprocess.check_output([BIN / 'nativeC', 'export', source, entry, 'vive_probe']))
    # dlopen reuses a loaded path even when another source exports the same name.
    lib = Path(tempfile.mkdtemp(dir=work)) / (entry + '.so')
    subprocess.run([os.getenv('CC', 'cc'), '-std=c11', '-O2', '-shared', '-fPIC',
                    '-I', CORE / 'runtime', c, '-o', lib], check=True)
    probe = ctypes.CDLL(str(lib)).vive_probe
    word = ctypes.c_uint64
    probe.argtypes = [word, ctypes.POINTER(word)]
    probe.restype = ctypes.c_bool
    for x, expected in cases:
        observed = subprocess.check_output([BIN / 'vive', 'run', source, entry, str(x)])
        assert json.loads(observed) == {'status': 'ok', 'result': expected}, observed
        result = word(7)
        assert probe(x, ctypes.byref(result)) and result.value == expected


def iteration(work):
    source = HERE / 'map_iteration.vive'
    run_native_and_reference(work, source, 'run', [(0, 0), (2**64 - 1, 2**64 - 1)])
    bad = work / 'invalid_anchor.vive'
    bad.write_text("""import std.map as table
pub fn stale(edit map:table.Map<word,word>) -> left:word
  view := &map
  using cursor := table.iter(view)
  drop view
  view = &map
  invoke table.iter_len view cursor left ?
""")
    error = subprocess.run([BIN / 'vive', 'check', bad], capture_output=True, text=True)
    assert error.returncode == 1 and 'live read' in error.stderr and "'cursor'" in error.stderr, error.stderr


def table_frame(work):
    source = HERE / 'frame.vive'
    run_native_and_reference(work, source, 'insert_or_default', [(0,41), (1,42), (2**64-1,42)])
    package = work / 'frame'
    package.mkdir()
    (package/'vive.toml').write_text("""[package]
language = "1"
name = "frame"
version = "1"
[[module]]
name = "frame"
sources = ["lib.vive"]
""")
    body = package/'lib.vive'
    body.write_text(source.read_text())
    check = [CORE.parent/'vive', 'package', 'check', package, '--cache', work/'cache']
    subprocess.run(check, check=True, capture_output=True)
    # Either private helper can fill the cell and then refuse. Both changes
    # must revoke the caller's cached permission for its unconditional put.
    for before in ('value := 41', 'invoke empty cells ?'):
        body.write_text(source.read_text().replace(before, 'x := 99\n  slots.put cells 0 x ?\n  ' + before))
        refused = subprocess.run(check, capture_output=True, text=True)
        assert refused.returncode == 1 and "'cells' must be vacant" in refused.stderr, refused.stderr


def consumed_anchors(work):
    source = work / 'consume_parent.vive'
    source.write_text("""pub opaque record Cursor anchored bytes index:word
pub sealed variant Step anchored bytes = Ready cursor:Cursor | Done
pub fn open(view:bytes, take step:Step@view) -> cursor:Cursor@view
  match step
    Ready(held) => return move held
    Done => fail
""")
    subprocess.run([BIN / 'vive', 'check', source], check=True, capture_output=True)
    for declaration, construct in (
        ('opaque record Item anchored bytes data:bytes', 'pack item root'),
        ('sealed variant Item anchored bytes = Some data:bytes | None', 'inject item Some root'),
    ):
        # Moving the only descriptor would let the write bypass the live payload.
        source.write_text(f"""{declaration}
proc bad in packet:mutbytes ok = err =
  locals root?:bytes item?:Item@root
  bytes.window root packet 0 1 ?
  {construct}
  bytes.store packet 0 99 -> done done
done:
  drop item
  return ok
end
""")
        error = subprocess.run([BIN / 'vive', 'check', source], capture_output=True, text=True)
        assert error.returncode == 1 and "'root' is not definitely live" in error.stderr, error.stderr


def ordinary(work):
    run_native_and_reference(work, HERE / 'offsets.vive', 'digits', [(4, 423)])
    run_native_and_reference(work, SOURCE, 'round_trip', [(0, 100), (41, 142), (2**64-1, 100)])
    bad = work / 'invalidate.vive'
    source = SOURCE.read_text()
    bad.write_text(source + """
fn invalidate(edit map:Index<owner>, query:&Utf8String) -> value:word
  view := &map
  result := search(view, query)
  match result
    Missing => fail
    Found(hit) =>
      field version := read_hit(view, move hit)
      table.clear(edit map)
      return field[0]
""")
    error = subprocess.run([BIN / 'vive', 'check', bad], capture_output=True, text=True)
    assert error.returncode == 1 and 'live read' in error.stderr, error.stderr

    bad.write_text(source + """
fn wrong<T>(map:&table.Map<PackedBytes,Item<T>>, item:&Item<T>) -> hit:Hit<T>@map
  hit = Hit(&item.payload, item.revision)
""")
    error = subprocess.run([BIN / 'vive', 'check', bad], capture_output=True, text=True)
    assert error.returncode == 1 and "must derive from 'map'" in error.stderr, error.stderr


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory).resolve()
        lexical_imports(work)
        indexed_imports(work)
        value_imports(work)
        selected_providers(work)
        typed_worker_origins(work)
        fixed_record_and_generic(work)
        typed_linked_names(work)
        typed_path_scopes(work)
        typed_template_paths(work)
        typed_helper_paths(work)
        typed_argument_origins(work)
        typed_alias_layout(work)
        typed_generated_fields(work)
        typed_closure_scopes(work)
        generated_protocols(work)
        typed_instance_scopes(work)
        typed_interface_paths(work)
        typed_receivers(work)
        typed_catalogs(work)
        imported_marker_names(work)
        field_markers(work)
        relayed_fields(work)
        ordinary(work)
        iteration(work)
        consumed_anchors(work)
        table_frame(work)
    print('Typed module, native and reference, both ordinary exits and loan refusal passed')
