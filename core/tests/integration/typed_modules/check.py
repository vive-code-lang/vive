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


def lexical_imports(work):
    util = work / 'util'
    util.mkdir()
    (util / 'steps.vive').write_text("""module util /* qualifier */ . steps;
pub fn next(x:word) -> y:word = x +% 1;
""")
    caller = work / 'step.vive'
    caller.write_text("import util.steps as s\nfn increment(x:word) -> y:word = s.next(x)?\n")
    run_native_and_reference(work, caller, 'increment', [(4, 5)])

    (util / 'bits.vive').write_text('module util.bits; pub flip(x:Bool) -> Bool => !x;')
    (util / 'flag.vive').write_text('module util.flag; import util.bits; pub set() -> Bool => bits.flip(false);')
    caller.write_text("""module step;
import util.flag;
enabled() -> Bool => flag.set();
pub fn plus(x:word) -> n:word = enabled()? +% x;
""")
    run_native_and_reference(work, caller, 'plus', [(4, 5)])

    app = HERE / 'consumer.vive'
    observed = subprocess.check_output([BIN / 'vive', 'run', app, 'exercise', '3'])
    assert json.loads(observed) == {'status':'ok','result':126}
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


def typed_path_scopes(work):
    for name, delta, field in [("low", 2, "a"), ("high", 7, "b")]:
        (work / f"{name}.vive").write_text(f"""module {name}
pub record Cell {field}:word derive copy forget
places built:Cell
pub fn make(x:word) -> out:Cell
  let built
  built = Cell(x +% {delta})
  return built
fn secret() -> out:word
  return 8
""")
    (work / "bridge.vive").write_text("pub import low (Cell as Item, make as get)\n")
    source = r"""import bridge (
  Item, get as left
), "h\u{69}gh.vive" as h
pub fn choose(x:word) -> result:word
  first:Item := left(x)?
  next := h.make(first.a)?
  return next.b +% min(8, 5)
"""
    app = work / "client.vive"
    app.write_text(source)
    run_native_and_reference(work, app, "choose", [(1, 15)])
    frame = work / "fields.vive"
    frame.write_text("""import bridge (get)
frame Slots dispose via get
end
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
    for row, error in [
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
    (work / "schema.vive").write_text("pub host Row value:word\n")
    app.write_text("""import schema as s (Row as Item)
pub proc first in rows:slice.Item value?:word ok = value err =
  locals row:Item
  get row rows 0 ?
  field value row s.Row.value
  return ok
end
""")
    subprocess.run([BIN / "vive", "check", app], check=True, capture_output=True)


def typed_template_paths(work):
    (work / "inputs.vive").write_text("""pub signature Read(n:word)
pub family Read name
  pub record name value:word derive copy forget
pub fragment Add(place item, syntax operation=Default)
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
  expand inputs.Add(count)
  expand inputs.Add(count, Send)
  return Box(count)
""")
    (work / "client.vive").write_text("""import reader (Options as Params, Box)
instantiate reader.Options(Local)
pub fn answer(..Params) -> result:word
  data:Box := reader.read(n)?
  x := Local(data.value)
  return x.value
""")
    client = work / "client.vive"
    run_native_and_reference(work, client, "answer", [(4, 14)])
    # Deleting the provider's helper cannot expose the client's Send.
    owner = work / "inputs.vive"
    owner.write_text(owner.read_text().replace("fragment Send(", "fragment Other("))
    result = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
    assert result.returncode == 1 and "unknown declaration family 'Send'" in result.stderr, result


def typed_helper_paths(work):
    provider = work / "provider.vive"
    provider.write_text("""fn step(n:word) -> result:word
  return n +% 2
pub fragment Add(place item, syntax worker=step)
  expand Both(item, worker)
pub record Mark n:word derive copy forget
fragment Both(place dst, syntax f) local cell
  cell := Mark(dst)
  dst = step(f(cell.n)?)?
pub family Snap
  fn keep(x:word):word => x
  pub fn read(x:word):word => keep(x)?
""")
    (work / "bridge.vive").write_text("pub import provider (Add as Go, Snap)\n")
    client = work / "client.vive"
    client.write_text("""import bridge (Go)
record Mark other:word derive copy forget
namespace snap
  instantiate bridge.Snap
fn step(n:word) -> result:word
  return n +% 8
pub fn score(n:word) -> answer:word
  x := snap_read(n)?
  expand Go(x)
  expand Go(x, step)
  return x
""")
    run_native_and_reference(work, client, "score", [(4, 18)])
    provider.write_text(provider.read_text().replace("fn step(", "fn other("))
    error = subprocess.run([BIN / "vive", "check", client], capture_output=True, text=True)
    assert error.returncode == 1 and "'step' is not in the template" in error.stderr, error


def typed_argument_origins(work):
    (work / "firm.vive").write_text("""methods step as read
pub type Unit = u8
pub record Mark<T> n:T derive copy forget
fn step<T>(item:Mark<T>) -> out:T
  return item.n
pub fragment Read(place dst, syntax Arg) local cell
  cell:Mark<Arg> := Mark<Arg>(dst)
  dst = step<Arg>(cell)?
  dst = cell.read<Arg>()?
""")
    client = work / "mix.vive"
    client.write_text("""import firm (Read)
type Unit = word
pub record Mark<T> other:T derive copy forget
pub fn mix(x:word):word
  n := x
  expand Read(n, Unit)
  return n
""")
    run_native_and_reference(work, client, "mix", [(256, 256)])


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
  return row.read()?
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
end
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
  return Private::A + total + Cost.group[index]
""")
    run_native_and_reference(work, app, "price", [(0, 32), (1, 40)])


def value_imports(work):
    for name, increment in [('alpha', 2), ('beta', 7)]:
        (work / f'{name}.vive').write_text(f"""module {name};
domain Word = 0..18446744073709551615;
pub value(x:Word) -> Word {{ return x +% {increment}; }}
hidden(x:Word) -> Word {{ return x; }}
""")
    (work / 'bridge.vive').write_text('imports alpha\n')
    app = work / 'caller.vive'
    app.write_text("""imports bridge
import alpha
import ./beta as right
fn mixed(x:word) -> answer:word = value(x)? +% alpha.value(x)? *% 10 +% right.value(x)?
""")
    output = work / 'moved' / 'caller.vive'
    output.parent.mkdir()
    subprocess.run([CORE.parent / 'surface/vive', 'emit-core-export', app,
                    '--entry', 'mixed', '--output', output], check=True)
    run_native_and_reference(work, output, 'mixed', [(3, 65)])
    app.write_text('import std.utf8\n'
                   'fn valid(x:word) -> result:word = utf8.valid("é")? +% x\n')
    run_native_and_reference(work, app, 'valid', [(4, 5)])

    # The place body and a lowered bytes helper both begin at 5:5 in different files.
    app.write_text("""module mixed;
import std.utf8;
import std.bytes as b;
pub same(view lhs:Bytes, view rhs:Bytes) -> Bool => utf8.valid(lhs) && b.equal(lhs,rhs);
pub fn present(x:word) -> n:word { n = same("é","é")? +% x; }
""")
    run_native_and_reference(work, app, 'present', [(4, 5)])
    subprocess.run([CORE.parent / 'surface/vive', 'emit-core-exports', app,
                    '--entry', 'present', '--output-dir', work / 'joint'], check=True)
    shared = work / 'joint_client.vive'
    imports = ['import std.utf8', 'import joint/0-present']
    for order in (imports, imports[::-1]):
        shared.write_text('\n'.join(order) + '\n')
        result = subprocess.check_output([BIN / 'vive', 'run', shared, 'present', '4'])
        assert json.loads(result) == {'status':'ok','result':5}
    (work / 'mixed.vive').write_text(app.read_text())
    wrapper = work / 'wrapper.vive'
    wrapper.write_text('module wrapper; import mixed;\n'
                       'pub equal(view a:Bytes, view b:Bytes) -> Bool => mixed.same(a,b);\n')
    subprocess.run([CORE.parent / 'surface/vive', 'emit-core-exports', wrapper,
                    '--entry', 'equal', '--output-dir', work / 'wrapped'], check=True)
    shared.write_text('import std.utf8\nimport wrapped/0-equal\n')
    subprocess.run([BIN / 'vive', 'check', shared], check=True)
    capture = work / 'mixed.vir'
    subprocess.run([BIN / 'vive', 'opt', 'repro', app, 'present', '--out', capture], check=True)
    app.unlink()
    restored = subprocess.check_output([BIN / 'vive', 'opt', 'replay', capture,
                                        'present', '--emit', 'reference', '--', '4'])
    assert json.loads(restored) == {'status':'ok','result':5}

    # The value and its private Core provider share a spelling.
    (work / 'utfcheck.vive').write_text("""module utfcheck;
import std.utf8;
pub utf8_validate(view data:Bytes) -> Bool => utf8.valid(data);
""")
    app.write_text('import utfcheck\nfn checked(x:word) -> n:word = utfcheck.utf8_validate("é")? +% x\n')
    run_native_and_reference(work, app, 'checked', [(4, 5)])

    for name in ('first', 'second'):
        (work / f'{name}.vive').write_text(f'module {name};\n' + """import std.vector as v;
pub allocated() -> Bool {
  match v.init(4) {
    Err(_) => { return false; }
    Ok(vec) => { gone := v.release(vec); return true; }
  }
}
""")
    app.write_text("""module allocation;
import first;
import second;
both() -> Bool => first.allocated() && second.allocated();
pub fn count(x:word) -> n:word = both()? +% x;
""")
    run_native_and_reference(work, app, 'count', [(7, 8)])

    (work / 'factory.vive').write_text("""module factory;
import std.vector as v;
pub create() -> Result[v.Vector,v.Refused] => v.init(4);
""")
    app.write_text("""module storage;
import factory;
import std.vector as v;
allocated() -> Bool {
  pending := factory.create();
  match pending {
    Err(_) => { return false; }
    Ok(vec) => { gone := v.release(vec); return true; }
  }
}
pub fn stored(x:word) -> n:word = allocated()? +% x;
""")
    run_native_and_reference(work, app, 'stored', [(7, 8)])

    for alias, provider in [('left', 'alpha'), ('right', 'beta')]:
        app.write_text(f"""import alpha as left
import beta as right
fn mixed(x:word) -> word = {alias}.hidden(x)?
""")
        refused = subprocess.run([BIN / 'vive', 'check', app], capture_output=True, text=True)
        assert refused.returncode == 1 and f"'{alias}.hidden' is private" in refused.stderr, refused.stderr
        assert f"{provider}.vive:" in refused.stderr, refused.stderr


def imported_marker_names(work):
    (work / 'provider.vive').write_text("""module provider;
pub type fresh = word;
pub type root = word;
pub type vacant = word;
""")
    app = work / 'carry.vive'
    app.write_text("""import provider.vive
import publication
import transaction
record Row payload:vacant
proc untouched in item:array<vacant,2> pending:vacant ok = pending:vacant err =
  return ok
end
proc carry in x:fresh y:root @txn:fresh @pub:root ok x:fresh y:root @txn:fresh @pub:root err =
  return ok
end
""")
    subprocess.run([BIN / 'vive', 'check', app], check=True)


def field_markers(work):
    source = work / 'fields.vive'
    source.write_text("""private record Cell<T> else:T derive copy forget
private fn lend<T>(page:ref<Cell<T>>) -> item:ref<T>@page
  item = &page.else
fn updated(x:word) -> word
  page := Cell(Cell(x))
  old := page.else.else
  page.else.else = x +% 1
  item := lend(&page)?
  return old +% item.else
proc copied in val x:word result?:word ok = result err =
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
    mixed = HERE / 'selected.vive'
    value = work / 'value.vive'
    value.write_text(mixed.read_text().split('pub fn')[0])
    provider = work / 'refusal #1.vive'
    provider.write_bytes((HERE / 'refuse.vive').read_bytes())
    for client in (value, mixed):
        run = [surface, 'run', client, '--entry', 'valid', '--inputs', '["hex:c3a9"]']
        assert json.loads(subprocess.check_output(run))['value'] is True
        override = subprocess.check_output([*run, '--core-library', provider])
        assert json.loads(override)['value'] is False

    moved = work / 'moved' / 'explicit.vive'
    subprocess.run([surface, 'emit-core-export', mixed, '--entry', 'present',
                    '--export-name', 'selected', '--output', moved,
                    '--core-library', provider], check=True)
    run_native_and_reference(work, moved, 'selected', [(4, 4)])
    elsewhere = subprocess.check_output([BIN / 'vive', 'run', moved, 'selected', '4'],
                                        env=dict(os.environ, VIVE_LIBRARY_ROOT=str(work)))
    assert json.loads(elsewhere) == {'status':'ok','result':4}
    capture = work / 'selected.vir'
    subprocess.run([BIN / 'vive', 'opt', 'repro', moved, 'selected', '--out', capture], check=True)
    provider.unlink()
    deferred = work / 'deferred.vive'
    deferred.write_text('import std.utf8\nproviders "refusal #1"\n')
    missing = subprocess.run([BIN / 'vive', 'check', deferred], capture_output=True, text=True)
    assert missing.returncode and f'{deferred}:2:' in missing.stderr and provider.name in missing.stderr, missing.stderr
    replay = subprocess.check_output([BIN / 'vive', 'opt', 'replay', capture,
                                      'selected', '--emit', 'reference', '--', '4'])
    assert json.loads(replay) == {'status':'ok','result':4}


def shared_providers(work):
    shared = work / 'shared'
    shared.mkdir()
    for name in ['selected', 'refuse']:
        (shared / f'{name}.vive').write_bytes((HERE / f'{name}.vive').read_bytes())
    (shared / 'bridge.vive').write_text('import selected.vive\nfn pass(x:word) -> n:word = present(x)?\n')
    body = 'import bridge.vive\nfn {}(x:word) -> n:word = pass(x)?\n'
    (shared / 'left.vive').write_text('providers refuse\n' + body.format('left'))
    right, app = shared / 'right.vive', shared / 'app.vive'
    for order in ['left right', 'right left']:
        app.write_text(f'imports {order}\nfn test(x:word) -> n:word = right(x)?\n')
        right.write_text(body.format('right'))
        bad = subprocess.run([BIN / 'vive', 'check', app], capture_output=True, text=True)
        assert bad.returncode and 'conflicting providers' in bad.stderr and 'selected.vive' in bad.stderr, bad.stderr
        right.write_text('providers ./refuse.vive\n' + body.format('right'))
        got = json.loads(subprocess.check_output([BIN / 'vive', 'run', app, 'test', '4']))
        assert got == {'status':'ok','result':4}


def run_native_and_reference(work, source, entry, cases):
    c = work / (entry + '.c')
    c.write_bytes(subprocess.check_output([BIN / 'nativeC', 'export', source, entry, 'vive_probe']))
    lib = work / (entry + '.so')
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
  using cursor := table.iter(view)?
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
surface = ["lib.vive"]
""")
    body = package/'lib.vive'
    body.write_text(source.read_text())
    check = [CORE.parent/'vive', 'package', 'check', package, '--cache', work/'cache']
    subprocess.run(check, check=True, capture_output=True)
    # Either private helper can fill the cell and then refuse. Both changes
    # must revoke the caller's cached permission for its unconditional put.
    for before in ('value = 41;', 'invoke empty<word>(cells)?;'):
        body.write_text(source.read_text().replace(before, 'x = 99; slots.put(cells,0,x)?; ' + before))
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
    bad.write_text(source.replace('  ref.load(check,', '  invoke table.clear map either\n  ref.load(check,'))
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
        value_imports(work)
        selected_providers(work)
        shared_providers(work)
        typed_path_scopes(work)
        typed_template_paths(work)
        typed_helper_paths(work)
        typed_argument_origins(work)
        typed_receivers(work)
        typed_catalogs(work)
        imported_marker_names(work)
        field_markers(work)
        ordinary(work)
        iteration(work)
        consumed_anchors(work)
        table_frame(work)
    print('Typed module, native and reference, both ordinary exits and loan refusal passed')
