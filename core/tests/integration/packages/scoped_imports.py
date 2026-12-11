"""Transitive package lookups and policy selections agree on cold and warm builds."""
from pathlib import Path
from zipfile import ZipFile
import json
import shutil
import subprocess

from check import run_groups

HERE = Path(__file__).resolve().parent
METHODS = HERE.parents[2] / "bench/static-methods"


def package(work, name, body, *deps, module=None):
    pkg = work / name
    pkg.mkdir(exist_ok=True)
    manifest = f'[package]\nname="{name}"\nversion="1"\n[dependencies]\n'
    manifest += "".join(f'{dep}="../{dep}"\n' for dep in deps)
    if module:
        manifest += f'[[module]]\nname="{module}"\nsurface=["lib.vive"]\n'
    (pkg / "vive.toml").write_text(manifest)
    (pkg / "lib.vive").write_text(body)
    return pkg


def invoke(pkg, action="check", *args, cache="cache", error=None):
    driver = Path(__file__).resolve().parents[4] / "vive"
    result = subprocess.run([driver, "package", action, pkg, *args,
                             "--cache", pkg.parent / cache], text=True, capture_output=True)
    if error:
        assert result.returncode == 1 and error in result.stderr, result
    else:
        assert result.returncode == 0, result.stderr
        return json.loads(result.stdout)


def sibling_files(work):
    body = "fn client(x:word) -> y:word = next(read(x)?)?\n"
    pkg = package(work, "siblings", "import channel.vive\nimport next-row.vive\n" + body)
    # Code names and instruction labels can spell directives at the left margin.
    (pkg / "channel.vive").write_text("""codes Width = echo
codes Aliased =
  import Missing as Name
codes Plain
codes Width
imports Next echo
pub signature Phantom
family Example
  expand Missing
end
pub signature Input x:word
static codes Copy =
  static for member in Width
    member
fn size() -> n:word = Copy.len
fn same x:array<word,Width.len> -> y:array<word,1> = x
family Aliases(K)
  codes K
  imports Next
  end
instantiate Aliases(Action)
private fn echo(x) -> value:word
  return x
proc read in x:word out?:word ok = out err =
  call echo x out -> signature no
signature: return ok
no: return err
end
""")
    provider = pkg / "next-row.vive"
    source = "fn next(x:word) -> y:word = x +% 1\n"
    provider.write_text(source)
    expected = invoke(pkg)["checked"]
    assert invoke(pkg, "run", "--entry", "size")["result"] == 1
    client = pkg / "lib.vive"
    client.write_text("# Local providers\nimports channel next-row # order matters\n" + body)
    assert invoke(pkg, cache="cold")["checked"] == expected
    invoke(pkg)
    provider.write_text("private " + source)
    invoke(pkg, error="'next' is private")
    provider.unlink()
    invoke(pkg, error="lib.vive:2")
    client.write_text("imports no.path\n" + body)
    invoke(pkg, error="expected one or more file names or relative paths")
    client.write_text("static for name in [a, b]\n  imports name\n")
    invoke(pkg, error="file imports must be written outside templates")


def layout_imports(work):
    layout = "type Cell = bytes<u16be>\n"
    provider = package(work, "formats", layout)
    app = package(work, "reading", "imports reader sibling\n", provider.name)
    (app / "sibling.vive").write_text("")
    read = "fn first(data:bytes) -> value:word = data.Cell[0]\n"
    (app / "reader.vive").write_text(read)
    invoke(app)
    # A dependency procedure cannot expose an unimported sibling's layout.
    (provider / "lib.vive").write_text("fn other() -> n:word = 1\n")
    (app / "sibling.vive").write_text(layout)
    invoke(app, error="unknown byte layout")
    (app / "reader.vive").write_text("imports sibling\n" + read)
    invoke(app)


def layout_peer(work):
    name = "edit-row.vive"
    header = f"private record Row open in {name} value:word\n"
    create = ("fn row_create(n:word) -> item:Row = Row(n)\n"
              "private adjust open in edit-row.vive x:word -> y:word = x +% 1\n")
    read = "fn row_read(item:&Row) -> answer:word = item.value\n"
    pkg = package(work, "peers", """imports edit-row
fn probe(n:word) -> answer:word
  using item := row_create(n)?
  advance(edit item)?
  return row_read(&item)?
""")
    owner, peer = pkg / "row.vive", pkg / name
    peer.write_text("pub imports row\nfn advance(edit item:Row)\n  with edit item as v\n    v = adjust(v)?\n" + read)
    owner.write_text(header + create)
    assert invoke(pkg, "run", "--entry", "probe", "--inputs", "41")["result"] == 42
    owner.write_text(header.replace(f" open in {name}", "") + create)
    invoke(pkg, error="unknown record 'Row'")
    owner.write_text(header + create)
    assert invoke(pkg, "run", "--entry", "probe", "--inputs", "41")["result"] == 42
    client = pkg / "lib.vive"
    client.write_text("pub imports edit-row\n" + read.replace("row_read", "read_here"))
    invoke(pkg, error="'Row' is private")
    client.write_text("pub imports edit-row\n")
    other = package(work, "outsider", "imports edit-row\n", pkg.name)
    (other / name).write_text(read.replace("row_read", "read_here"))
    invoke(other, error="'Row' is private")


def layout_origins(work):
    library = package(work, "layout", "import sub/owner.vive\n")
    (library / "sub").mkdir()
    client = package(work, "nested", "")
    (client / "vive.toml").write_text('[package]\nname="layout"\nversion="1/sub"\n[dependencies]\nlayout="../layout"\n')
    # A version suffix must never act as a directory in another package.
    for file, grant in (("owner", ""), ("peer", "open in peer.vive ")):
        (library / "sub/owner.vive").write_text(f"private record Row {grant}value:word\n")
        (client / "lib.vive").write_text(f"imports {file}\n")
        (client / f"{file}.vive").write_text("proc peek in row:ref<Row> x?:word ok row x err row\n"
                                             "  read.place x row value\n  return ok\nend\n")
        invoke(client, error="'Row' is private")
    (library / "sub/owner.vive").write_text("record Row value:word\n")
    invoke(client)
    # A packed dependency retains the original owners inside its closure.
    (library / "sub/owner.vive").write_text("private record Row open in peer.vive value:word\n")
    relay = package(work, "relay", "fn marker() -> n:word = 1\n", library.name)
    invoke(relay, "pack", "-o", str(work / "relay.vpkg"))
    (client / "vive.toml").write_text('[package]\nname="layout"\nversion="1"\n[dependencies]\nrelay="../relay.vpkg"\n')
    (client / "sub").mkdir()
    (client / "peer.vive").rename(client / "sub/peer.vive")
    (client / "lib.vive").write_text("import sub/peer.vive\n")
    invoke(client, error="already contains package 'layout@1'")


def callable_peer(work):
    owner = "private pick<T> open in edit-row.vive x:T -> y:T\n  dup y x\n"
    read = "fn selected x:word -> y:word\n  pick .. ?\n"
    client = "imports edit-row\nfn probe x:word -> answer:word\n  selected x y ?\n  return y +% 1\n"
    pkg = package(work, "callable-peer", client)
    source, sibling = pkg / "row.vive", pkg / "edit-row.vive"
    source.write_text(owner)
    sibling.write_text("pub imports row\n" + read)
    assert invoke(pkg, "run", "--entry", "probe", "--inputs", "41")["result"] == 42
    source.write_text(owner.replace(" open in edit-row.vive", ""))
    invoke(pkg, error="'pick' is private")
    source.write_text(owner)
    assert invoke(pkg, "run", "--entry", "probe", "--inputs", "41")["result"] == 42
    (pkg / "lib.vive").write_text("pub imports edit-row\n" + read.replace("selected", "outside"))
    invoke(pkg, error="'pick' is private")
    (pkg / "lib.vive").write_text("pub imports edit-row\n")
    other = package(work, "unrelated", "imports edit-row\n", pkg.name)
    (other / "edit-row.vive").write_text("fn outside x:word -> y:word\n  invoke pick x y ?\n")
    invoke(other, error="'pick' is private")


def public_imports(work):
    pkg = package(work, "steps", """imports facade
namespace lane
fn run() -> out:word = next()? +% lane_next()?
""")
    (pkg / "detail").mkdir()
    (pkg / "facade.vive").write_text("pub imports detail/steps.vive\nimports values\n")
    (pkg / "values.vive").write_text("""private record Row value:word
fn lane_make(n:word) -> row:Row = Row(n)
fn next() -> n:word = 1
fn lane_next() -> n:word = 2
""")
    for prefix, total in [("pub ", 4), ("", 3), ("pub ", 4)]:
        (pkg / "detail/steps.vive").write_text(prefix + "imports ../values\n")
        assert invoke(pkg, "run", "--entry", "lane_run")["result"] == total
    (pkg / "lib.vive").write_text("imports facade\nnamespace lane\nfn run() -> out:word = make(9)?.value\n")
    invoke(pkg, error="private to its module")


def public_signatures(work):
    source = """struct StoreCell total:u32
types Store: Cell
places: u32
signature edit: ..state:Cell
signature Delta(amount=8)
pub signature Update state ..Delta
pub signature Read data:bytes
pub signature Pair ..left:Read ..right:Read
"""
    client = """struct LocalCell time:word
types Local: Cell
places: word
signature: state:Cell
fn update ..Update -> result:u32
  total += amount
  return total
fn select ..Pair -> data:bytes@right.data
  return right.data[..]
fn run() -> result:word
  state := StoreCell(7)
  return word(update(edit state)?)
"""
    lib = package(work, "groups", "imports left right\n" + client)
    owner = lib / "owner.vive"
    owner.write_text(source)
    for side in ("left", "right"):
        (lib / f"{side}.vive").write_text("pub imports owner\n")
    assert invoke(lib, "run", "--entry", "run")["result"] == 15
    owner.write_text(source.replace("amount=8", "amount=5"))
    assert invoke(lib, "run", "--entry", "run")["result"] == 12

    main = lib / "lib.vive"
    (lib / "other.vive").write_text("pub signature Update value:word\n")
    (lib / "right.vive").write_text("pub imports other\n")
    invoke(lib, error="ambiguous signature 'Update'")
    main.write_text("imports left right owner\n" + client)
    assert invoke(lib, "run", "--entry", "run")["result"] == 12
    main.write_text("pub imports left\n")
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[dependencies]", 'templates=["lib.vive"]\n[dependencies]'))
    report = invoke(lib, "signature", "--entry", "Update")
    update, = report["templates"]
    assert update["parameters"] == [{"name": "state", "type": "StoreCell", "mode": "edit", "opens": []},
                                     {"name": "amount", "type": "u32", "mode": "read", "default": "5"}]
    archive = work / "groups.vpkg"
    invoke(lib, "pack", "-o", archive)
    shutil.rmtree(lib)
    assert invoke(archive, "signature", "--entry", "Update") == report
    app = package(work, "use_groups", client)
    with (app / "vive.toml").open("a") as f:
        f.write('groups={artifact="../groups.vpkg"}\n')
    assert invoke(app, "run", "--entry", "run")["result"] == 12
    main = app / "lib.vive"
    main.write_text(client.replace("return right.data[..]", "return left.data[..]"))
    invoke(app, error="must derive from")
    main.write_text("fn use ..Delta -> result:word = amount\n")
    invoke(app, error="unknown signature 'Delta'")
    main.write_text("fn use ..Pair left:word -> result:word = left\n")
    invoke(app, error="duplicate input name 'left'")

    # Discovery and import must agree on the keys in a published catalog.
    with ZipFile(archive) as src:
        payload = {name: src.read(name) for name in src.namelist()}
    main.write_text(client)
    for key, problem in [("xxRead", "invalid package template key"), ("..Update", "conflicting package declaration")]:
        api = json.loads(payload["interface.json"])
        row = next(item for item in api["templates"] if item[0] == "..Read")
        row[0] = key
        with ZipFile(archive, "w") as dst:
            for name, data in payload.items():
                dst.writestr(name, json.dumps(api) if name == "interface.json" else data)
        invoke(archive, "signature", "--entry", "Pair", error=problem)
        invoke(app, error=problem)

    # Both files import each other. The groups first form an acyclic chain.
    files = package(work, "mutual_groups", "imports a\nfn read ..First -> result:word = value\n")
    (files / "a.vive").write_text("imports b\npub signature First ..Second\npub signature Base value:word\n")
    b = files / "b.vive"
    b.write_text("imports a\npub signature Second ..Base\n")
    invoke(files)
    b.write_text("imports a\npub signature Second ..First\n")
    invoke(files, error="cyclic signature")
    b.write_text("imports b\npub signature Second ..Late\npub signature Late value:word\n")
    invoke(files, error="unknown signature")


def public_templates(work):
    entry = "imports desk index\ninstantiate Answer run\n"
    pkg = package(work, "templates", entry)
    client = pkg / "lib.vive"
    source = """family Answer name
  fn name() -> value:word
    expand Fill value
fragment Fill dst
  dst = 7
"""
    # A diamond has one provider. Hiding its last edge invalidates a warm read.
    (pkg / "owner.vive").write_text(source)
    (pkg / "desk.vive").write_text("pub import index.vive\n")
    index = pkg / "index.vive"
    index.write_text("pub imports owner\n")
    assert invoke(pkg, "run", "--entry", "run")["result"] == 7
    index.write_text("imports owner\n")
    for cache in ("cache", "cold"):
        invoke(pkg, cache=cache, error="unknown declaration family 'Answer'")
    # The nested fragment resolves at the use site.
    index.write_text("pub imports owner other\n")
    (pkg / "other.vive").write_text("fragment Fill dst\n  dst = 8\n")
    invoke(pkg, error="ambiguous declaration family 'Fill'")
    client.write_text("imports other\n" + entry)
    assert invoke(pkg, "run", "--entry", "run")["result"] == 8
    client.write_text(entry + "fragment Fill dst\n  dst = 9\n")
    assert invoke(pkg, "run", "--entry", "run")["result"] == 9
    # A generated host leaf belongs to the instantiating file.
    (pkg / "owner.vive").write_text("family Host name\n  pub extern c name x:word -> value:word = read_word\n")
    client.write_text("imports desk\ninstantiate Host sample\n")
    manifest = pkg / "vive.toml"
    head = manifest.read_text() + '[exports]\nsample="vive_sample"\n[native]\n'
    args = ("emit", "-o", str(work / "host"))
    manifest.write_text(head + 'trust=["templates@1/owner.vive","templates@1/desk.vive"]\n')
    invoke(pkg, *args, error="requires host trust for declaring module 'templates@1/lib.vive'")
    manifest.write_text(head + 'trust=["templates@1/lib.vive"]\n')
    invoke(pkg, *args)


def fragment_lookups(work):
    provider = package(work, "behavior", "")
    source = provider / "lib.vive"
    api = package(work, "bridge", "", provider.name)
    app = package(work, "choice", """imports rules
calls ext: *
types Ready: *
fn choose() -> value:word
  value = 1
  expand Assign value
""", api.name)
    (app / "rules.vive").write_text("pub imports nested\nfragment Assign x\n  touch x\n")
    (app / "nested.vive").write_text("fragment touch x\n  x = 3\n")

    def read(cache="cache"):
        return invoke(app, "run", "--entry", "choose", cache=cache)["result"]

    assert read() == 3
    source.write_text("private fn touch x:word\n  return\nfn extra() -> x:word = 0\n")
    assert invoke(app)["admitted_packages"] == ["behavior@1"]
    for name in ("touch", "ext_touch"):
        source.write_text(f"fn {name} x:word\n  return\n")
        assert read() == read("cold-" + name) == 1
        source.write_text("")
        assert read() == 3
    source.write_text("struct Readytouch item:word\n")
    for cache in ("cache", "cold-type"):
        invoke(app, cache=cache, error="unknown or malformed instruction 'touch value'")


def private_constructor_lookup(work):
    provider = package(work, "hidden", "")
    app = package(work, "visible", """struct Item cell:word
variant Kind = Present cell:word | Missing derive copy forget
fn sample() -> value:word
  row := Item(7)
  let kind:Kind = Present(row.cell)
  return row.cell +% kind.tag
""", provider.name)
    invoke(app)
    (provider / "lib.vive").write_text("private fn Item(input:word) -> result:word = input +% 42\n"
                                        "private fn Present(input:word) -> result:word = input\n")
    for cache in ("cache", "cold-constructor"):
        assert invoke(app, "run", "--entry", "sample", cache=cache)["result"] == 7


def first_publication(work):
    provider = package(work, "catalog", "pub signature Options(n:word=8)\n")
    api = package(work, "shelf", "", provider.name)
    app = package(work, "reader_client", """imports helpers
fn picked ..Options -> result:word = n
fn read() -> result:word = picked()?
""", api.name)
    (app / "helpers.vive").write_text("pub imports fallback\n")
    (app / "fallback.vive").write_text("pub signature Options(n:word=3)\n")
    assert invoke(app, "run", "--entry", "read")["result"] == 3
    manifest = provider / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[dependencies]", 'templates=["lib.vive"]\n[dependencies]'))
    for cache in ("cache", "cold-publication"):
        assert invoke(app, "run", "--entry", "read", cache=cache)["result"] == 8


def table_dependencies(work):
    color = """private fn bias(i:word) -> n:word
  guard i < {limit}
  return i
fn shade(i:word) -> n:word = bias(i)?
fn spare(i:word) -> n:word = i +% {offset}
"""
    provider = package(work, "shades", color.format(limit=8, offset=1))
    app = package(work, "paint", """fragment Tint k
  return shade(k)?
fn paint(i:word) -> n:word
  tabulate 4
  Tint i
fn trim(i:word) -> n:word = spare(i)?
""", provider.name)
    with (app / "vive.toml").open("a") as manifest:
        manifest.write('[exports]\npaint="vive_paint"\n')
    emit = ("emit", "-o", str(work / "paint-c"))
    # Introduce a computed table on an edit. Its helpers must be visible
    # without making the unrelated spare() body an admission dependency.
    source = app / "lib.vive"
    staged = source.read_text()
    source.write_text(staged.replace("  tabulate 4\n", ""))
    invoke(app, *emit)
    source.write_text(staged)
    invoke(app, *emit)
    (provider / "lib.vive").write_text(color.format(limit=8, offset=2))
    assert "paint@1" not in invoke(app, *emit)["admitted_packages"]
    (provider / "lib.vive").write_text(color.format(limit=3, offset=2))
    invoke(app, *emit, error="'paint'[3]: initializer refused")


def typed_empty(work):
    body = """module owner;
private mobile record Rows<T> derive zero { cells:slots<T>; }
private mobile record Index<T> derive zero(mask: word.max) {
  rows:Rows<T>;
  mask:word=8;
}
pub fn index_mask<T>(row:&Index<T>) -> n:word = row.mask;
pub fn ordinary() -> n:word {
  let rows:Rows<word> = ..0;
  using a := Index<word>(move rows);
  using b := Index<word>(..0);
  return a.mask + b.mask;
}
"""
    plain = body.replace(" derive zero(mask: word.max)", "").replace(" derive zero", "")
    owner = package(work, "owner", plain)
    prior = package(work, "prior", "type Old<T> = Index<T>\n", owner.name)
    invoke(prior, "pack", "-o", work / "prior.vpkg")
    bridge = package(work, "bridge", "type Bucket<T> = Index<slots<T>>\n", owner.name)
    client = """private mobile record Cache item:Bucket<word> derive zero
fn probe() -> n:word
  using cache:Cache = ..0
  return index_mask(&cache.item)? ^ ordinary()?
"""
    app = package(work, "empty", client, bridge.name)
    archive = work / "bridge.vpkg"
    manifest = app / "vive.toml"
    source = manifest.read_text()
    packed = source.replace('"../bridge"', '{artifact="../bridge.vpkg"}')
    packed += 'prior={artifact="../prior.vpkg"}\n'
    for n, token in ((2**64 - 1, "word.max"), (63, "63")):
        (owner / "lib.vive").write_text(body.replace("word.max", token))
        invoke(bridge, "pack", "-o", archive)
        # Native fault recovery uses the record's empty value. Both archives
        # must agree when it is introduced or its field defaults change.
        manifest.write_text(packed)
        invoke(app, error="duplicate visible declaration type/")
        invoke(prior, "pack", "-o", work / "prior.vpkg")
        for route in (source, packed):
            manifest.write_text(route)
            assert invoke(app, "run", "--entry", "probe")["result"] == n ^ 8

    (app / "lib.vive").write_text(client.replace("index_mask(&cache.item)?", "cache.item.mask"))
    invoke(app, error="private to its module")
    (app / "lib.vive").write_text(client)
    (owner / "lib.vive").write_text(plain)
    invoke(bridge, "pack", "-o", archive)
    invoke(prior, "pack", "-o", work / "prior.vpkg")
    invoke(app, error="provide an initial value")

    # This peer can inspect the outer product while its child stays opaque.
    peer = package(work, "partial", """imports records
fn read() -> :word
  using x:Outer = ..0
  return value(&x)?
""")
    (peer / "records.vive").write_text("""private mobile record Inner cells:slots<word> code:word
private mobile record Outer open in lib.vive item:Inner derive zero
fn value(x:&Outer) -> :word = x.item.code
""")
    assert invoke(peer, "run", "--entry", "read")["result"] == 0


def child_fields(work):
    decl = "struct Span start limit:word\nstruct Page bounds(start limit):Span tag:u8\n"
    lib = package(work, "viewshape", decl)
    app = package(work, "extent", "fn width(page:Page) -> length:word = page.limit - page.start\n", lib.name)
    invoke(app)
    # Removing a selection keeps the physical layout but invalidates the shorter read.
    (lib / "lib.vive").write_text(decl.replace("bounds(start limit)", "bounds(start)"))
    invoke(app, error="has no field 'limit'")

    all_fields = decl.replace("bounds(start limit)", "bounds(*)")
    (lib / "lib.vive").write_text(all_fields)
    invoke(app)
    (lib / "lib.vive").write_text(all_fields.replace("start limit:word", "start stop:word"))
    invoke(app, error="has no field 'limit'")


def opened_types(work):
    rows = package(work, "rows", "struct LaneKey first:word\n")
    extra = package(work, "extra", "") / "lib.vive"
    app = package(work, "keys", """types Lane: *
types Signal: *
codes Color = Red Green
fn value(row:Key) -> n:word = row.first
fn flag() -> n:word = maskof(Color, Red)
""", rows.name, extra.parent.name)
    invoke(app)
    extra.write_text("struct Lanerow first:word\n")
    assert "keys@1" not in invoke(app)["admitted_packages"]
    for name, reason in [("Key", "Key"), ("SignalKey", "Key"), ("Lanemaskof", "expects 1 field, found 2")]:
        extra.write_text(f"struct {name} second:word\n")
        for cache in ("cache", "cold"):
            invoke(app, cache=cache, error=reason)

    local = """types Lane: *
types Signal: *
fn key(n:word) -> :word
  let keys:Key[1] = ..0
  keys[0].first = n
  return keys[0].first
"""
    (app / "lib.vive").write_text(local)
    extra.write_text("")
    invoke(app)
    extra.write_text("struct SignalKey second:word\n")
    invoke(app, error="ambiguous short name 'Key'")
    (app / "lib.vive").write_text("types Lane: Key\n" + local)
    assert invoke(app, "run", "--entry", "key", "--inputs", "9")["result"] == 9

    constructor = "types Lane: *\ntypes Signal: *\nfn key(n:word) -> :word = Key(n)?\n"
    (app / "lib.vive").write_text(constructor)
    invoke(app, error="ambiguous short name 'Key'")
    (app / "lib.vive").write_text(constructor + "fn Key(n:word) -> :word = n +% 1\n")
    assert invoke(app, "run", "--entry", "key", "--inputs", "9")["result"] == 10

    variant = """types Lane: *
types Signal: *
variant LaneMaybe<T> = Empty | Some value:T derive copy forget
variant SignalMaybe<T> = Empty | Some value:T derive copy forget
fn key(n:word) -> :word
  item := Maybe.Some(n)
  return item.tag
"""
    (app / "lib.vive").write_text(variant)
    invoke(app, error="ambiguous short name 'Maybe'")


def type_namespaces(work):
    root = work / "type-namespaces"
    root.mkdir()
    for stem, ty, bias in [("Sensor", "word", 2), ("Clock", "u32", 11)]:
        name = stem.lower()
        pkg = package(root, name, f"""pub imports readings
static for (label, n) in {stem}Field
  fn {name}_bias_{{label}}() -> :word = {{n}}
""")
        (pkg / "readings.vive").write_text(f"""namespace {name}
places: word
type {stem}Input = word
fn make x:{stem}Input -> :Row = row(x)?
namespace types {stem}
types {stem}: Pair
codes Bias = low={bias} high={bias + 1}
codes Field c columns bias:u8<Bias>
  first low
  last high
type Sample = {ty}
struct Pair ..Field:Sample
private type Values = Pair
struct Row pair:Values readings:Sample[Field.len]
static for label in {stem}Field
  fn read_{{label}} x -> :Sample = {ty}(x + Field::{{label}}.bias)
fn row x -> :Row
  let pair:Pair = ..0
  static for label in Pair
    pair.label = read_{{label}}(x)?
  Row(pair, .(5 7))
""")
        invoke(pkg, "pack", "--profile", "release", "-o", root / (name + ".vpkg"))

    conflict = package(root, "conflict", "namespace types Sensor\nstruct Row x:word\ntypes Clock: Row\n", "clock")
    invoke(conflict, error="type name 'Row' is already in scope")
    unselected = package(root, "unselected", "fn read(x:Row) -> :word = 0\n", "sensor", "clock")
    invoke(unselected, error="unknown record 'Row'")

    app = package(root, "app", """places: word
fn first x:SensorInput -> :SensorRow = sensor_make(x + sensor_bias_first()?)?
fn second x:ClockInput -> :ClockRow = clock_make(x + clock_bias_last()?)?
""", "sensor", "clock")
    client = app / "consumer.c"
    client.write_text("""#include "api.h"
#define sensor(n, key, bias) sensor_##n = bias,
#define clock(n, key, bias) clock_##n = bias,
enum { VIVE_CODES_SENSOR_FIELD(sensor) VIVE_CODES_CLOCK_FIELD(clock) };
int main(void) {
    vv_obj_SensorRow a;
    vv_obj_ClockRow b;
    return !(sensor_first == 2 && clock_last == 12 &&
             vive_first(3, &a) && a.f0.f0 == 7 && a.f1.data[1] == 7 &&
             vive_second(3, &b) && b.f0.f1 == 27 && b.f1.data[0] == 5);
}
""")
    manifest = app / "vive.toml"
    source = manifest.read_text() + '[exports]\nfirst="vive_first"\nsecond="vive_second"\n'
    packed = source
    for name in ("sensor", "clock"):
        packed = packed.replace(f'"../{name}"', f'{{artifact="../{name}.vpkg"}}')
    lib, exe = app / "lib.so", app / "consumer"
    for providers in (source, packed):
        manifest.write_text(providers)
        invoke(app, "build", "--profile", "release", "--kind", "shared", "-o", lib, "--header", app / "api.h")
        subprocess.run(["cc", "-std=c11", client, lib, "-o", exe], check=True)
        subprocess.run([exe], check=True)


def opened_families(work):
    tags = package(work, "tags", """codes LanePhase = Busy=7 Ready=9
codes LaneLeaf = X Y
codes LaneUnused = Z
codes Trees = Leaf
codes Canon = X Y
""")
    other = package(work, "other", "") / "lib.vive"
    body = """types Lane: *
types Signal: *
codes: Phase::*
fn phase(k:word) -> n:word
  if k in Phase::[Busy Ready] return Phase.len
  return Ready
fn sum() -> n:word
  total = 0
  static for tree in Trees
    static for member in tree
      total += Canon::{member}
  return total
"""
    app = package(work, "prefixes", body, tags.name, other.parent.name)
    assert invoke(app, "run", "--entry", "phase", "--inputs", "0")["result"] == 9
    other.write_text("struct Unused field:word\n")
    assert "prefixes@1" not in invoke(app)["admitted_packages"]
    # Both a file-level selection and an interpolated static selector
    # disappear before body lowering. Their provider choices still matter.
    for declaration, reason in (("struct SignalPhase id:word", "ambiguous short name 'Phase'"),
                                ("struct Leaf missing:word", "unknown code 'Canon::missing'")):
        other.write_text(declaration + "\n")
        for cache in ("cache", "cold"):
            invoke(app, cache=cache, error=reason)
    other.write_text("codes Phase = Busy=2 Ready=4\n")
    assert invoke(app, "run", "--entry", "phase", "--inputs", "0")["result"] == 4
    other.write_text("codes SignalPhase = Busy=2 Ready=4\n")
    invoke(app, error="ambiguous short name 'Phase'")
    source = app / "lib.vive"
    source.write_text("types Lane: Phase\n" + body)
    assert invoke(app, "run", "--entry", "phase", "--inputs", "0")["result"] == 9
    source.write_text(source.read_text().replace("codes: Phase::*", "codes: Phase::* LanePhase"))
    invoke(app, error="duplicate code family")

    # A record and a code family both supply iterable names.
    other.write_text("struct SignalPhase id:word\n")
    loop = """types Lane: *
types Signal: *
fn count(): word
  total := 0
  static for item in Phase
    total += 1
  return total
"""
    source.write_text(loop)
    invoke(app, error="ambiguous short name 'Phase'")
    for owner, count in (("Lane", 2), ("Signal", 1)):
        source.write_text(f"types {owner}: Phase\n" + loop)
        assert invoke(app, "run", "--entry", "count")["result"] == count

    # The only short-name read here disappears during declaration expansion.
    source.write_text("""types Lane: *
types Signal: *
static codes Summary =
  static tag := Phase::Ready
  Selected=tag
fn count -> n:word = Summary::Selected
""")
    other.write_text("")
    assert invoke(app, "run", "--entry", "count")["result"] == 9
    other.write_text("struct SignalPhase id:word\n")
    invoke(app, error="ambiguous short name 'Phase'")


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


def policy_diamond(work):
    methods = """method pick<T> in r:ref<T> x:word out?:word ok = out err =
proc apply<T> in r:ref<T> x:word out?:word ok = out err =
  call pick<T> r x out ?
  return ok
end
"""
    package(work, "methods", methods)
    for side in ("Left", "Right"):
        body = f"""record {side}
private proc choose in r:ref<{side}> x:word out?:word ok = out err =
  set out x
  return ok
end
bind pick<{side}> choose
"""
        package(work, side, body, "methods")
    package(work, "joint", "", "Left", "Right")
    pkg = package(work, "caller", """proc forward in x:word out?:word ok = out err =
  locals p:Right r:ref<Right>
  pack p
  ref.local r p
  call apply<Right> r x out else refused
  drop r
  drop p
  return ok
refused:
  drop r
  drop p
  return err
end
""", "joint", "Left")
    assert invoke(pkg, "run", "--entry", "forward", "--inputs", "7")["result"] == 7
    for side in ("Left", "Right"):
        source = work / side / "lib.vive"
        source.write_text(source.read_text().replace("choose", "increment").replace("set out x", "add out x 1"))
        changed = invoke(pkg)
        assert ("caller@1" in changed["admitted_packages"]) == (side == "Right"), changed
    assert invoke(pkg, "run", "--entry", "forward", "--inputs", "7")["result"] == 8


def shared_numeric_predicate(work):
    """The same nominal specialization is private in both calling units."""
    pkg = package(work, "compare", """module order;
pub domain Digit = 0..9;
pub less[T](a:T,b:T)->Bool { return a<b; }
pub below(a:Digit,b:Digit)->Bool { return less(a,b); }
""", module="order")
    with (pkg / "vive.toml").open("a") as manifest:
        manifest.write('[[module]]\nname="range"\nsurface=["range.vive"]\n')
    (pkg / "range.vive").write_text("""module range;
import order as o;
pub inside(x:o.Digit)->Bool { return o.less(2,x) && o.below(x,7); }
""")
    run = ("run", "--entry", "range.inside", "--inputs")
    assert invoke(pkg, *run, "4")["result"] == 1
    assert invoke(pkg, *run, "2")["result"] == 0


def physical_import_qualifiers(work):
    """Qualified package paths resolve locally and two targets cannot share an alias."""
    pkg = package(work, "ports", "fn value(): word = 7\n")
    with (pkg / "vive.toml").open("a") as manifest:
        manifest.write('[[module]]\nname="low"\ncore=["lib.vive"]\n'
                       '[[module]]\nname="high"\ncore=["high.vive"]\n'
                       '[[module]]\nname="reader"\ncore=["reader.vive"]\n')
    (pkg / "high.vive").write_text("fn value(): word = 42\n")
    caller = pkg / "reader.vive"
    body = "fn get(): word = p.value()?\n"
    caller.write_text("import ports.low as p\n" + body)
    assert invoke(pkg, "run", "--entry", "reader.get")["result"] == 7
    caller.write_text("import ports.low as 99\nfn get(): word = 7\n")
    invoke(pkg, error="invalid import qualifier '99'")
    (pkg / "disk.vive").write_text("module disk; pub record Cell { n:word; } pub fn value(): word { return 17; }")
    for target in ("low", "disk.vive"):
        caller.write_text(f"import {target} as p\nimport high as p\n" + body)
        invoke(pkg, error="ambiguous import qualifier 'p'")

    caller.write_text("import disk.vive as d\nfn get(): word\n"
                      "  cell := d.Cell(17)\n  n := cell.n\n  drop(cell)\n  return n\n")
    assert invoke(pkg, "run", "--entry", "reader.get")["result"] == 17

    plain = pkg / "plain.vive"
    plain.write_text("fn other(): word = 3\n")
    caller.write_text("imports disk plain\nfn get(): word = value()?\n")
    assert invoke(pkg, "run", "--entry", "reader.get")["result"] == 17
    plain.write_text("fn value(): word = 3\n")
    invoke(pkg, error="ambiguous procedure 'value'")
    caller.write_text("imports disk plain\nproc get in answer?:word ok = answer err =\n"
                      "call value answer ?\nreturn ok\nend\n")
    invoke(pkg, error="ambiguous procedure 'value'")


def qualifier_and_local_value(work):
    package(work, "pairs", """module pairs;
pub domain N = 0..9;
pub record Pair { a:N; b:N; }
pub next(n:N)->N { return n; }
""", module="pairs")
    client = package(work, "pair_client", """module client;
import pairs as p;
pub read(n:p.N)->p.N {
    p := p.Pair(n,2);
    return p.next(p.a);
}
""", "pairs", module="client")
    assert invoke(client, "run", "--entry", "client.read", "--inputs", "5")["result"] == 5


def registered_type_annotations(work):
    package(work, "numbers", """module digits;
pub domain N=0..9;
domain Hidden=0..1;
pub next(n:N)->N { return n; }
""", module="digits")
    source = """module reader;
domain Flag=0..1;
yes(x:reader.Flag)->Bool { return x==1; }
pub read(n:digits.N)->digits.N {
    copy:numbers.digits.N := n;
    flag:reader.Flag := 1;
    if yes(flag) { return copy; }
    return 0;
}
"""
    client = package(work, "type_reader", source, "numbers", module="reader")
    assert invoke(client, "run", "--entry", "reader.read", "--inputs", "7")["result"] == 7
    unit = client / "lib.vive"
    unit.write_text(source.replace("return copy;", "return digits.next(copy);"))
    invoke(client, error="module digits is not imported")
    unit.write_text(source.replace("numbers.digits.N", "digits.Hidden"))
    invoke(client, error="lib.vive:5:10: S_TYPE: unknown or private shared type digits.Hidden")


def logical_ambiguity(work):
    # The second supplier's dotted module name is also an exact
    # package-qualified spelling in the first supplier.
    package(work, "alpha", "module x; pub f(b:Bool)->Bool { return b; }", module="x")
    package(work, "beta", "module alpha.x; pub f(b:Bool)->Bool { return !b; }", module="alpha.x")
    client = package(work, "qualified", """module consumer;
import alpha.x;
import beta.alpha.x as other;
pub both(b:Bool)->Bool { return x.f(b) && !other.f(b); }
""", "alpha", "beta", module="consumer")
    assert invoke(client, "run", "--entry", "consumer.both", "--inputs", "1")["result"] == 1
    package(work, "beta.alpha", "module x; pub f(b:Bool)->Bool { return b; }", module="x")
    spec = client / "vive.toml"
    spec.write_text(spec.read_text().replace("[dependencies]", '[dependencies]\n"beta.alpha"="../beta.alpha"'))
    invoke(client, error="ambiguous imported module beta.alpha.x")

    source = "module m; pub f(x:Bool)->Bool { return x; }"
    package(work, "one", source, module="m")
    package(work, "two", "module z; pub f(x:Bool)->Bool { return x; }", module="z")
    package(work, "bridge", "", "two")
    root = package(work, "client", "module c; import m as a; pub f(x:Bool)->Bool { return a.f(x); }",
                   "one", "bridge", module="c")
    invoke(root)
    package(work, "two", source, module="m")
    for cache in ("cache", "cold"):
        invoke(root, cache=cache, error="ambiguous imported module m")
    (root / "lib.vive").write_text("module c; import one.m as a; pub f(x:Bool)->Bool { return a.f(x); }")
    invoke(root)


def open_receiver(work):
    declarations = (METHODS / "receiver.vive").read_text().partition("private proc via<")[0]
    exact = "bind finish<Policy,Ticket> settle\n"
    lib = package(work, "receiver", declarations.replace(exact, ""))
    mid = package(work, "mid", """proc relay<T> in p:ref<Policy> item:T result?:word ok p result err p
  call finish<Policy,T> p item result ?
  return ok
end
proc use in p:ref<Policy> item:word result?:word ok p result err p
  call relay<word> p item result ?
  return ok
end
""", "receiver")
    before = invoke(mid, "interface")
    # The word call keeps its target. The open relay can now settle Tickets
    # through an exact implementation, so its inferred obligations change.
    (lib / "lib.vive").write_text(declarations)
    warm = invoke(mid, "interface")
    assert warm == invoke(mid, "interface", cache="cold")
    assert warm["contracts"]["proc/relay"] != before["contracts"]["proc/relay"]


def private_fault(work):
    # Risk already makes the generic potentially faulty. Changing an opaque
    # helper makes even Fast unsafe while the caller owns a Receipt.
    source = (METHODS / "callbacks.vive").read_text().partition("proc hold")[0]
    source = source.replace("  call digest", "  call opaque ?\n  call digest")
    source += "private proc opaque in - ok - err -\n  return ok\nend\n"
    vendor = package(work, "vendor", source)
    client = (HERE / "held-callback.vive").read_text().replace("call hold receipt", "call forwarded")
    app = package(work, "app", client, "vendor")
    invoke(app)
    (vendor / "lib.vive").write_text(source.removesuffix("  return ok\nend\n") + "  fault\nend\n")
    for cache in ("cache", "cold"):
        invoke(app, cache=cache, error="fault unwind: 'Receipt' has no implicit disposer")


def scope(work):
    leaf = package(work, "base", "places: word\nfn other(x) -> value = x\n")
    package(work, "shortcut", "places: word\nfn min(x, y) -> value = x\n", "base")
    package(work, "through", "", "base")
    package(work, "right", "places: word\nfn f(x) -> value = min(x, 1)\n", "through")
    root = package(work, "all", "", "shortcut", "right")
    assert invoke(root, "run", "--entry", "f", "--inputs", "7")["result"] == 1
    (leaf / "lib.vive").write_text("places: word\nfn min(x, y) -> value = x\n")
    invoke(root, error="min")
    package(work, "shortcut", "", "base")
    for cache in ("cache", "cold"):
        assert invoke(root, "run", "--entry", "f", "--inputs", "7", cache=cache)["result"] == 7


def export_promises(work):
    # No caller instantiates T. An edit can strengthen the open obligation
    # even when the result slots and present-day specializations agree.
    template = """proc compute<T> in x:ref<T> out?:word ok = out err =
  set out 42
  return ok
end
"""
    lib = package(work, "stable", template)
    app = package(work, "downstream", "", "stable")
    baseline = invoke(lib, "contract")
    spec = lib / "promises.json"
    spec.write_text(json.dumps(baseline))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="promises.json"'))
    invoke(app)
    (lib / "lib.vive").write_text(template.replace("set out 42", "ref.hash out x"))
    for cache in ("cache", "cold"):
        invoke(app, cache=cache, error="compute.requires now needs")
    newer = invoke(lib, "contract")
    spec.write_text(json.dumps(newer))
    invoke(app)
    # Changing just the ceiling must take effect on a fully warm cache.
    spec.write_text(json.dumps(baseline))
    invoke(app, error="compute.requires now needs")
    spec.write_text(json.dumps(newer))
    (lib / "lib.vive").write_text(template)
    invoke(app)
    artifact = work / "stable.vpkg"
    invoke(lib, "pack", "--no-summaries", "-o", str(artifact))
    assert invoke(artifact, "contract", "--entry", "compute") == baseline

    # Both versions are well-typed. Only the original parent is promised.
    borrowed = """proc keep in a:ref<word> b:ref<word> out?:ref<word>@a ok = out err =
  borrow.place out a
  return ok
end
"""
    (lib / "lib.vive").write_text(borrowed)
    spec.write_text(json.dumps(invoke(lib, "contract")))
    invoke(app)
    (lib / "lib.vive").write_text(borrowed.replace("@a", "@b").replace("out a", "out b"))
    invoke(app, error="keep.frame changed")


if __name__ == "__main__":
    run_groups(
        (sibling_files, layout_imports, layout_peer, callable_peer, layout_origins, public_imports),
        (public_templates, fragment_lookups, private_constructor_lookup, public_signatures,
         first_publication, table_dependencies),
        (typed_empty, child_fields, opened_types, type_namespaces, registered_type_annotations, opened_families),
        (opened_calls, explicit_selections, packed_diamond, receiver_calls, receiver_namespaces,
         qualified_receivers, projected_inputs, conversion_input),
        (scope, shared_numeric_predicate, physical_import_qualifiers, qualifier_and_local_value, logical_ambiguity,
         policy_diamond, open_receiver, private_fault, export_promises),
    )
    print("Scoped aliases, missing calls and specialized policy edits passed.")
