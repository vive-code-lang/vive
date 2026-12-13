"""Check sibling files, shared layouts and public imports."""
from check import run
from scoped_imports import invoke, package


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


def layout_origins(work):
    library = package(work, "layout", "import sub/owner.vive\n")
    (library / "sub").mkdir()
    client = package(work, "nested", "")
    (client / "vive.toml").write_text('[package]\nlanguage="1"\nname="layout"\nversion="1/sub"\n[dependencies]\nlayout="../layout"\n')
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
    (client / "vive.toml").write_text('[package]\nlanguage="1"\nname="layout"\nversion="1"\n[dependencies]\nrelay="../relay.vpkg"\n')
    (client / "sub").mkdir()
    (client / "peer.vive").rename(client / "sub/peer.vive")
    (client / "lib.vive").write_text("import sub/peer.vive\n")
    invoke(client, error="already contains package 'layout@1'")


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


if __name__ == "__main__":
    run(sibling_files, layout_imports, layout_peer, callable_peer, layout_origins, public_imports)
