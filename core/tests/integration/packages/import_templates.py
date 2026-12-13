"""Resolve templates, declarations and table edits through dependencies."""
import json
import shutil
from zipfile import ZipFile

from check import run
from scoped_imports import invoke, package


def public_templates(work):
    entry = "import desk (Answer), index\ninstantiate Answer run\n"
    pkg = package(work, "templates", entry)
    client = pkg / "lib.vive"
    source = """pub family Answer name
  pub fn name() -> value:word
    expand Fill value
    return value
fragment Fill(place dst)
  dst = 7
"""
    # A diamond has one provider. Hiding its last edge invalidates a warm read.
    owner = pkg / "owner.vive"
    owner.write_text(source)
    desk = pkg / "desk.vive"
    desk.write_text("pub import index (Answer)\n")
    index = pkg / "index.vive"
    index.write_text("pub import owner (Answer)\n")
    assert invoke(pkg, "run", "--entry", "run")["result"] == 7
    index.write_text("import owner (Answer)\n")
    for cache in ("cache", "cold"):
        invoke(pkg, cache=cache, error="unknown declaration family 'Answer'")
    # The nested private fragment belongs to the declaring file.
    index.write_text("pub import owner (Answer), other (Fill)\n")
    (pkg / "other.vive").write_text("pub fragment Fill(place dst)\n  dst = 8\n")
    client.write_text("import other (Fill)\n" + entry)
    assert invoke(pkg, "run", "--entry", "run")["result"] == 7
    client.write_text(entry + "fragment Fill(place dst)\n  dst = 9\n")
    assert invoke(pkg, "run", "--entry", "run")["result"] == 7
    owner.write_text(source.replace("dst = 7", "dst = 4"))
    for cache in ("cache", "cold"):
        assert invoke(pkg, "run", "--entry", "run", cache=cache)["result"] == 4
    # A generated host leaf belongs to the instantiating file.
    owner.write_text("pub family Host name\n  pub extern c fn name x:word -> value:word = read_word\n")
    desk.write_text("pub import owner (Host)\n")
    client.write_text("import desk (Host)\ninstantiate Host sample\n")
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
    app = package(work, "choice", """import rules (Assign)
pub fn choose() -> value:word
  expand Assign value
  return value
""", api.name)
    (app / "rules.vive").write_text("import nested (touch)\npub fragment Assign(place x)\n  expand touch x\n")
    (app / "nested.vive").write_text("pub fragment touch(place x)\n  x = 3\n")

    assert invoke(app, "run", "--entry", "choose")["result"] == 3
    source.write_text("pub fn touch x:word\n  return\n")
    assert invoke(app)["admitted_packages"] == ["behavior@1"]
    for cache in ("cache", "cold"):
        assert invoke(app, "run", "--entry", "choose", cache=cache)["result"] == 3


def archive_fragments(work):
    lib = package(work, "counter", """pub fragment Update(place dst, syntax operation=Increment)
  expand operation dst
fragment Increment(place dst)
  dst = step(dst)?
fn step(n:word) -> answer:word
  return n +% 1
""")
    app = package(work, "ledger", """import counter
fragment Increment(place dst)
  dst = step(dst)?
fn step(n:word) -> answer:word
  return n +% 10
pub fn main() -> result:word
  total := 0
  expand counter.Update(total)
  expand counter.Update(total, Increment)
  return total
""", lib.name)
    assert invoke(app, "run", "--entry", "main")["result"] == 11
    invoke(lib, "pack", "--no-summaries", "-o", work / "counter.vpkg")
    manifest = app / "vive.toml"
    manifest.write_text(manifest.read_text().replace('counter="../counter"', 'counter={artifact="../counter.vpkg"}'))
    shutil.rmtree(lib)
    assert invoke(app, "run", "--entry", "main", cache="cold")["result"] == 11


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
  expand Tint i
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


if __name__ == "__main__":
    run(public_templates, fragment_lookups, archive_fragments, private_constructor_lookup, public_signatures,
        first_publication, table_dependencies)
