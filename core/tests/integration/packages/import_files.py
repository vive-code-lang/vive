"""Check sibling files, shared layouts and public imports."""
import json
from zipfile import ZipFile

from check import run
from scoped_imports import invoke, package


def sibling_files(work):
    body = ('import "next-row.vive" (next)\n'
            'pub fn client(x:word):word => next(read(x))\n')
    pkg = package(work, "siblings", 'pub import "channel.vive" (read, size)\n' + body)
    # Catalog members and instruction labels can spell header directives.
    (pkg / "channel.vive").write_text("""codes Width = echo
codes Aliased
  import Missing as Name
codes Plain
  codes Width
  imports Next echo
  pub signature Phantom
  family Example
  expand Missing
pub signature Input x:word
static codes Copy
  static for member in Width
    member
pub fn size():word => Copy::*.len
fn same(x:array<word,Width::*.len>):array<word,1> => x
family Aliases(K)
  codes K
    imports Next
instantiate Aliases(Action)
fn echo(x:word):word => x
pub proc read in x:word out?:word ok = out err =
  call echo x out -> signature no
signature: return ok
no: return err
end
""")
    provider = pkg / "next-row.vive"
    source = "pub fn next(x:word):word => x +% 1\n"
    provider.write_text(source)
    expected = invoke(pkg)["checked"]
    assert invoke(pkg, "run", "--entry", "size")["result"] == 1
    client = pkg / "lib.vive"
    client.write_text("# Local providers\npub import channel (read, size) # explicit selection\n" + body)
    assert invoke(pkg, cache="cold")["checked"] == expected
    invoke(pkg)
    provider.write_text(source.removeprefix("pub "))
    invoke(pkg, error="does not export 'next'")
    provider.unlink()
    invoke(pkg, error="lib.vive:3")
    client.write_text("import ../path\n" + body)
    invoke(pkg, error="expected an identifier")
    client.write_text("static for name in [a, b]\n  import name\n")
    invoke(pkg, error="file imports must be written outside templates")


def indexed_sibling(work):
    pkg = package(work, "prices", "")
    with (pkg / "vive.toml").open("a") as manifest:
        manifest.write('[[module]]\nname="book"\nsources=["lib.vive","user.vive"]\n')
    worker = "fn rate(edit v:word)\n  v = 29\n"
    table = "table rate word\n  3\n"
    for public, local in [(worker, "import proc rate\n" + table), (table, worker)]:
        (pkg / "lib.vive").write_text("pub " + public)
        (pkg / "user.vive").write_text(local + """pub fn item(i:word):word
  row := rate[i]
  amount := i
  rate(edit amount)
  return row +% amount
""")
        args = ("run", "--entry", "book.item", "--inputs")
        assert invoke(pkg, *args, "0")["result"] == 32
        assert invoke(pkg, *args, "1")["status"] == "err"


def layout_imports(work):
    layout = "pub type Cell = bytes<u16be>\n"
    provider = package(work, "formats", layout)
    app = package(work, "reading", "import reader\nimport sibling\n", provider.name)
    (app / "sibling.vive").write_text("")
    read = "pub fn first(data:bytes):word => data.Cell[0]\n"
    (app / "reader.vive").write_text("import formats (Cell)\n" + read)
    invoke(app)
    # A dependency procedure cannot expose an unimported sibling's layout.
    (provider / "lib.vive").write_text("pub fn other():word => 1\n")
    (app / "sibling.vive").write_text(layout)
    (app / "reader.vive").write_text("import formats (other)\n" + read)
    invoke(app, error="unknown byte layout")
    (app / "reader.vive").write_text("import sibling (Cell)\n" + read)
    invoke(app)

    local = package(work, "cells", layout + "pub packed Packet low:u16le[0]\n", module="wire")
    with (local / "vive.toml").open("a") as manifest:
        manifest.write('[[module]]\nname="client"\nsources=["client.vive"]\n')
    (local / "client.vive").write_text("""import wire (Cell as Big, Packet)
pub fn read():word
  data:u8[2] := [1,2]
  return data.Big[0] +% data.Packet.low
""")
    assert invoke(local, "run", "--entry", "client.read")["result"] == 258 + 513


def generated_sibling(work):
    pkg = package(work, "fields", """import "alias.vive" (Row)
static for field i in Row(..)
  pub fn rank_{field}():word => i
""")
    (pkg / "alias.vive").write_text("pub type Row = Pair\n")
    (pkg / "schema.vive").write_text("""static for name in [Pair]
  pub opaque record {name} open in lib.vive left right:word
""")
    manifest = pkg / "vive.toml"
    manifest.write_text(manifest.read_text().replace(
        "[dependencies]", 'sources=["schema.vive","lib.vive","alias.vive"]\n[dependencies]'))
    assert invoke(pkg, "run", "--entry", "rank_right")["result"] == 1


def layout_peer(work):
    header = "pub opaque record Row open in edit-row.vive value:word\n"
    create = ("pub fn row_create(n:word):Row => Row(n)\n"
              "fn adjust open in edit-row.vive (x:word):word => x +% 1\n")
    read = "pub fn row_read(item:&Row):word => item.value\n"
    pkg = package(work, "peers", """import "edit-row.vive" (row_create, advance, row_read)
pub fn probe(n:word):word
  using item := row_create(n)
  advance(edit item)
  return row_read(&item)
""")
    owner, peer = pkg / "row.vive", pkg / "edit-row.vive"
    peer.write_text("pub import row (Row, row_create)\npub fn advance(edit item:Row)\n"
                    "  with edit item as v\n    v = adjust(v)\n"
                    "static for field in Row(..)\n  pub fn row_read(item:&Row):word => item.{field}\n")
    owner.write_text(header + create)
    assert invoke(pkg, "run", "--entry", "probe", "--inputs", "41")["result"] == 42
    owner.write_text(header.replace(" open in edit-row.vive", "") + create)
    invoke(pkg, error="unknown record 'Row'")
    owner.write_text(header + create)
    assert invoke(pkg, "run", "--entry", "probe", "--inputs", "41")["result"] == 42
    client = pkg / "lib.vive"
    exports = 'pub import "edit-row.vive" (Row)\n'
    client.write_text(exports + read.replace("row_read", "read_here"))
    invoke(pkg, error="private to its module")
    client.write_text(exports)
    other = package(work, "outsider", 'import "edit-row.vive" as outsider\n', pkg.name)
    (other / peer.name).write_text("import peers (Row)\n" + read.replace("row_read", "read_here"))
    invoke(other, error="private to its module")


def callable_peer(work):
    owner = "fn pick<T> open in edit-row.vive (x:T):T => x\n"
    read = "pub fn selected(x:word):word => pick(x)\n"
    client = 'import "edit-row.vive" (selected)\npub fn probe(x:word):word => selected(x) +% 1\n'
    pkg = package(work, "callable-peer", client)
    source, peer = pkg / "row.vive", pkg / "edit-row.vive"
    source.write_text(owner)
    peer.write_text("import row\n" + read)
    assert invoke(pkg, "run", "--entry", "probe", "--inputs", "41")["result"] == 42
    source.write_text(owner.replace(" open in edit-row.vive", ""))
    invoke(pkg, error="'pick' is private")
    source.write_text(owner)
    assert invoke(pkg, "run", "--entry", "probe", "--inputs", "41")["result"] == 42
    exports = 'pub import "edit-row.vive" (selected)\n'
    (pkg / "lib.vive").write_text(exports + read.replace("selected", "outside"))
    invoke(pkg, error="'pick' is private")
    (pkg / "lib.vive").write_text(exports)
    other = package(work, "unrelated", 'import "edit-row.vive" as outsider\n', pkg.name)
    (other / peer.name).write_text("pub fn outside(x:word):word => pick(x)\n")
    invoke(other, error="'pick' is private")


def packed_sdk_peer(work):
    def test(owner, exports, imports, program, expected):
        relay = package(work, "sdkRelay", f"pub import std.{owner} ({exports})\n")
        with (relay / "vive.toml").open("a") as out:
            out.write(f'std = {{ modules = ["{owner}"] }}\n')
        invoke(relay, "pack", "-o", work / "sdk.vpkg")
        app = package(work, "both", f"import sdkRelay ({exports})\n" + program)
        with (app / "vive.toml").open("a") as out:
            out.write('sdkRelay = { artifact = "../sdk.vpkg" }\n')
            out.write(f"std = {{ modules = {json.dumps(imports)} }}\n")
        assert invoke(app, "run", "--entry", "probe")["result"] == expected

    test("btree", "btree_init, btree_is_empty", ["btree_set"], """import std.btree_set (btree_set_init, btree_set_is_empty)
pub fn probe():word
  using tree := btree_init<word,word>(4)
  using tags := btree_set_init<word>(4)
  return word(btree_is_empty(&tree)) +% word(btree_set_is_empty(&tags))
""", 2)

    test("vector_bulk", "vector_resize_copy", ["vector"], """import std.vector as v
pub fn probe():word
  using items := v.init<word>(4)
  vector_resize_copy(edit items, 9, 23)
  return v.copy_at(&items, 8)
""", 23)

    test("owned_map_core", "map_init", ["map", "packed_bytes"], """import std.map as m
import std.packed_bytes (PackedBytes)
pub fn probe():word
  using index := map_init<PackedBytes,word>(4)
  m.put_bytes(edit index, "abc", 42)
  return m.copy_bytes(&index, "abc")
""", 42)

    test("slice_natural_order", "slice_sort", ["slice_stable_by", "vector"], """import std.vector as v
pub fn probe():word
  using items := v.init<word>(3)
  v.push(edit items, 7)
  v.push(edit items, 2)
  v.push(edit items, 5)
  slice_sort(edit items[0,3])
  return v.copy_at(&items, 0)
""", 2)


def layout_origins(work):
    library = package(work, "layout", 'pub import "sub/owner.vive" (Row)\n')
    (library / "sub").mkdir()
    client = package(work, "nested", "")
    (client / "vive.toml").write_text('[package]\nlanguage="1"\nname="layout"\nversion="1/sub"\n[dependencies]\nlayout="../layout"\n')
    # A version suffix must never act as a directory in another package.
    for file, grant in (("owner", ""), ("peer", "open in peer.vive ")):
        (library / "sub/owner.vive").write_text(f"pub opaque record Row {grant}value:word\n")
        (client / "lib.vive").write_text(f"import {file}\n")
        (client / f"{file}.vive").write_text("import layout (Row)\npub fn peek(row:&Row):word => row.value\n")
        invoke(client, error="private to its module")
    (library / "sub/owner.vive").write_text("pub record Row value:word\n")
    invoke(client)
    # A different module name avoids a duplicate-module error. The packed
    # relay still owns layout@1, so the client cannot impersonate its peer.
    (library / "sub/owner.vive").write_text("pub opaque record Row open in peer.vive value:word\n")
    relay = package(work, "relay", "pub import layout (Row)\n", library.name)
    invoke(relay, "pack", "-o", str(work / "relay.vpkg"))
    (client / "vive.toml").write_text(
        '[package]\nlanguage="1"\nname="layout"\nversion="1"\n'
        '[[module]]\nname="spoof"\nsources=["lib.vive"]\n[dependencies]\nrelay="../relay.vpkg"\n')
    (client / "sub").mkdir()
    (client / "sub/peer.vive").write_text("import relay (Row)\npub fn peek(row:&Row):word => row.value\n")
    (client / "lib.vive").write_text('import "sub/peer.vive" as peer\n')
    invoke(client, error="already contains package 'layout@1'")


def public_imports(work):
    pkg = package(work, "steps", """import facade (step, lane_next)
namespace lane
  pub fn run():word => step() +% lane_next()
""")
    (pkg / "detail").mkdir()
    (pkg / "facade.vive").write_text('pub import "detail/steps.vive" (step)\npub import values (lane_next, make)\n')
    (pkg / "values.vive").write_text("""pub opaque record Row value:word
pub fn make(n:word):Row => Row(n)
pub fn next():word => 1
namespace lane
  pub fn next():word => 2
""")
    for target, total in [("lane_next", 4), ("next", 3), ("lane_next", 4)]:
        (pkg / "detail/steps.vive").write_text(f'pub import "../values.vive" ({target} as step)\n')
        assert invoke(pkg, "run", "--entry", "lane_run")["result"] == total
    (pkg / "lib.vive").write_text("import facade (make)\nnamespace lane\n  pub fn run():word => make(9).value\n")
    invoke(pkg, error="private to its module")


def packed_reexport(work):
    """One body serves both paths through a diamond of archived aliases."""
    work = work / "packed-reexport"
    work.mkdir()
    firm = package(work, "firm", 'pub import "detail.vive" (fee as Price)\n')
    (firm / "detail.vive").write_text("pub fn fee(x:word):word => x +% 7\n")
    invoke(firm, "pack", "--body", "Price", "-o", work / "firm.vpkg")
    relay = package(work, "relay", "pub import firm (Price as Amount)\n")
    supplier = 'firm={artifact="../firm.vpkg"}\n'
    with (relay / "vive.toml").open("a") as manifest:
        manifest.write(supplier)
    archive = work / "relay.vpkg"
    invoke(relay, "pack", "-o", archive)
    app = package(work, "reader", "import relay (Amount as rate)\npub fn run(x:word):word => rate(x)\n")
    manifest = app / "vive.toml"
    alone = manifest.read_text() + 'relay={artifact="../relay.vpkg"}\n'
    manifest.write_text(alone)
    args = ("run", "--entry", "run", "--inputs", "3")
    invoke(app, *args, error="Repack relay@1 with --body 'Amount'")
    manifest.write_text(alone + supplier)
    assert invoke(app, *args)["result"] == 10
    joint = work / "reader.vpkg"
    invoke(app, "pack", "--body", "*", "-o", joint)
    with ZipFile(joint) as packed:
        image = json.loads(packed.read("interface.json"))
        assert len({m["signature"]["name"] for m in image["members"]}) == len(image["members"])
        assert len({h["file"] for h in image["headers"]}) == len(image["headers"])
    outer = package(work, "outer", "import reader (run as fee)\npub fn run(x:word):word => fee(x)\n")
    with (outer / "vive.toml").open("a") as out:
        out.write('reader={artifact="../reader.vpkg"}\n')
    assert invoke(outer, *args)["result"] == 10
    manifest.write_text(alone)
    invoke(relay, "pack", "--body", "Amount", "-o", archive)
    assert invoke(app, *args)["result"] == 10


if __name__ == "__main__":
    run(sibling_files, indexed_sibling, layout_imports, generated_sibling, layout_peer, callable_peer,
        packed_sdk_peer, layout_origins, public_imports, packed_reexport)
