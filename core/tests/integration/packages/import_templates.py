"""Resolve templates, declarations and table edits through dependencies."""
import json
import shutil
import subprocess
from zipfile import ZipFile

from check import ROOT, run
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

    # Calls, callbacks and mappers retain the private helper's issuer
    # when specialization reconstructs the generated declarations.
    owner.write_text("""extern c threadsafe noescape fn note(x:&word) -> y:word = read_word
extern c threadsafe noescape fn mark(x:word) = mark_word
pub family Host name
  pub map each u8 u8 mark
  pub extern c threadsafe noescape fn relay(x:&word) -> y:word = drive_word via note
  pub fn {name}(x:word):word => note(&x) +% relay(&x)
""")
    client.write_text("""import desk (Host)
instantiate Host pick
fn forward<T>(x:word):word => pick(x)
pub fn sample(x:word):word => forward<u8>(x)
""")
    head = head.replace('[exports]', '[exports]\neach="vive_each"')
    manifest.write_text(head + 'trust=["templates@1/lib.vive"]\n')
    invoke(pkg, *args, error="requires host trust for declaring module 'templates@1/owner.vive'")
    manifest.write_text(head + 'trust=["templates@1/lib.vive","templates@1/owner.vive"]\n')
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


def archive_files(archive):
    with ZipFile(archive) as src:
        return {name: src.read(name) for name in src.namelist()}


def replace_interface(archive, payload, api):
    with ZipFile(archive, "w") as dst:
        for name, data in payload.items():
            dst.writestr(name, json.dumps(api) if name == "interface.json" else data)


def pack_dependency(lib, app):
    name = lib.name
    invoke(lib, "pack", "-o", lib.parent / (name + ".vpkg"))
    manifest = app / "vive.toml"
    source = f'{name}="../{name}"'
    archive = f'{name}={{artifact="../{name}.vpkg"}}'
    manifest.write_text(manifest.read_text().replace(source, archive))
    shutil.rmtree(lib)


def fixed_defaults(work):
    body = """pub import left (Up as Step), left (Fees as Price), rates (Header,Amount2)
import left (Levy as Low)
pub codes Extra = Charge=3 Credit=255
type FeeWord = u16
type Coin = u8
pub fragment Add(place x, syntax action, syntax book, syntax extra, Price:word=3,
                 fee:FeeWord=extra::Charge, credit:Coin=extra::Credit, bonus:Coin=(credit +% 1))
  expand action(x)
  x += book::Base +% Price
  x += word(fee)
  x += word(bonus)
pub fn sum():word
  x := 0
  expand Add(x,Step,Price,Extra)
  return x
type Label = u8
pub type Scale = u8
pub bytefields Cell 4 tag:u8@2
record Row bit_width:word derive copy forget
pub bytefields Packet 4 tag:u8@1
pub family ReadTag(name,T)
  pub fn name(src:bytes)->out:word
    bytes.read(out,src,T.tag)?
instantiate ReadTag(readCell,Cell)
pub fragment Pick(place out, place src, syntax path)
  out = src.{path}
  static for (key,price) in [(Label.bit_width,3)]
    out += src.{key} +% price
codes Bands = Low=1 High=2
pub fragment Charge(place out, syntax book, syntax member)
  out = book::Base +% maskof(Bands,{member})
pub fn due() -> out:word
  expand Charge(out,Low,Low)
pub fragment ReadPrice(place out, place src, syntax field)
  bytes.read(out,src,field)?
pub fn readPrice(src:bytes):word
  price := 0
  expand ReadPrice(price,src,Header.tag)
  return price * 10 + readCell(src)
pub fragment Maximum(place out, syntax T, n:T=T.max)
  out = word(n)
pub codes Fee = Rate=3
pub fragment Total(place out, syntax prices, static base=u8(255), static fee=prices::Rate, static charge=(base + fee))
  out = word(charge)
pub fn bill [wrapping]() -> out:word
  expand Total(out,Fee)
pub fn quote() -> out:word
  expand Maximum(out,rates.Amount2)
pub fragment Width(place out, Label:Row, syntax T, syntax L)
  out = Label.bit_width +% T.`bit_width` +% L.extent
"""
    lib = package(work, "defaults", body)
    rates = lib / "rates.vive"
    offers = "pub type Amount2 = u8\npub bytefields Header 4 tag:u8@1\n"
    rates.write_text(offers)
    for name in ("left", "right"):
        (lib / f"{name}.vive").write_text("pub fragment Up(place x)\n  x += 1\npub codes Fees = Base=2\npub codes Levy = Base=1\n")
    (lib / "api.json").write_text(json.dumps(invoke(lib, "contract")))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    source = lib / "lib.vive"
    assert invoke(lib, "run", "--entry", "quote")["result"] == 255
    assert invoke(lib, "run", "--entry", "bill")["result"] == 2
    assert invoke(lib, "run", "--entry", "sum")["result"] == 9
    assert invoke(lib, "run", "--entry", "readPrice", "--inputs", "hex:00030200")["result"] == 32
    for old, new, entry in (("@1", "@2", "Header.type"), ("Amount2 = u8", "Amount2 = u16", "Amount2.type")):
        rates.write_text(offers.replace(old, new))
        invoke(lib, error=entry + " changed")
    rates.write_text(offers)
    for old, new, entry in (
        ("Rate=3", "Rate=4", "Fee.codes"),
        ("Charge=3", "Charge=4", "Extra.codes"),
        ("Credit=255", "Credit=7", "Extra.codes"),
        ("FeeWord = u16", "FeeWord = u8", "Add.template"),
        ("Coin = u8", "Coin = u16", "Add.template"),
        ("+% 1", "+ 1", "Add.template"),
        ("Scale = u8", "Scale = u16", "Scale.type"),
        ("Cell 4", "Cell 5", "Cell.type"),
        ("tag:u8@1", "tag:u8@3", "Packet.type"),
        ("left (Up", "right (Up", "Step.template"),
        ("left (Fees", "right (Fees", "Price.codes"),
    ):
        source.write_text(body.replace(old, new))
        invoke(lib, error=entry + " changed")
    source.write_text(body.replace("Label = u8", "Label = u16"))
    assert invoke(lib, "run", "--entry", "due")["result"] == 3
    source.write_text(body.replace("Charge(out,Low,Low)", "Charge(out,Low,High)"))
    assert invoke(lib, "run", "--entry", "due")["result"] == 5


def dimension_defaults(work):
    body = """codes Secret = A=1 B=2
pub fragment Read(place dst, x:word[N+margin+count], syntax K, syntax bias=0,
                  syntax base=1, syntax N=(base + bias),
                  syntax margin=2, syntax count=K::*.len)
  dst = x.len
pub fn size() -> n:word
  expand Read(n,[3,4,5,6,7],Secret)
"""
    lib = package(work, "counts", body)
    (lib / "api.json").write_text(json.dumps(invoke(lib, "contract", "--entry", "Read")))
    manifest = lib / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    source = lib / "lib.vive"
    for equivalent in (body.replace("Secret", "Prices"), body.replace("A=1 B=2", "A=6 B=7")):
        source.write_text(equivalent)
        assert invoke(lib, "run", "--entry", "size")["result"] == 5
    # Even a swap that preserves the default length changes the type when N is supplied.
    for a, b in ((2, 1), (3, 2), (1, 3)):
        changed = body.replace("base=1", f"base={a}").replace("margin=2", f"margin={b}")
        source.write_text(changed.replace("[3,4,5,6,7]", str([0] * (a + b + 2))))
        invoke(lib, error="Read.template changed")


def private_mapper_import(work):
    package(work, "owner", """proc unchanged in x:word ok = err =
  return ok
end
pub family Copy(name)
  pub map {name} u8 u8 unchanged
""")
    package(work, "bridge", "import owner (Copy)\ninstantiate Copy(copy_bytes)\n", "owner")
    app = package(work, "app", "pub import bridge (copy_bytes)\n", "bridge")
    # Opening the generated map needs the private mapper's signature.
    result = subprocess.run([ROOT/"vive", "package", "check", app, "--cache", work/"cache"],
                            check=True, capture_output=True, text=True)
    assert "PANIC" not in result.stderr, result.stderr


def packed_callback_grant(work):
    lib = package(work, "dispatch", """import hooks (tick)
fn pick<T>(x:f64):f64
  fault()
fn alternate(x:f64):f64 => tick(x) + x
bind pick<u16> alternate
fn visit<T>(row:&word,x:f64):f64 => pick<T>(x)
extern c threadsafe noescape fn drive(row:&word,x:f64) -> n:f64 = drive_row via visit<u16>
pub fn price(row:&word,x:f64):f64 => drive(row,x)
""")
    (lib / "hooks.vive").write_text("pub extern c threadsafe fn tick(x:f64) -> n:f64 = tick_row effect pure\n")
    with (lib / "vive.toml").open("a") as manifest:
        manifest.write('[native]\ntrust=["dispatch@1/lib.vive","dispatch@1/hooks.vive"]\n')
    app = package(work, "client", "import dispatch (price)\npub fn read(row:&word,x:f64):f64 => price(row,x)\n", lib.name)
    with (app / "vive.toml").open("a") as manifest:
        manifest.write('[exports]\nread="vive_price"\n[native]\ntrust=["dispatch@1/lib.vive"]\n')
    pack_dependency(lib, app)
    assert invoke(app, "interface")["requires_default_fp"] == ["read"]
    promises = invoke(app, "contract", "--entry", "read")["read"]["ensures"]
    assert "faultFree" in promises and "workerSafe" in promises
    target = work / "dispatch.so"
    invoke(app, "build", "-o", target, error="requires host grant 'dispatch@1/hooks.vive'")
    assert not target.exists()


def packed_selection(work):
    lib = package(work, "steps", """pub fragment Up(place x)
  x += 3
pub fragment Down(place x)
  x += 7
""")
    source = """pub import steps (Up as First)
pub fn main():word
  x := 0
  expand First(x)
  return x
"""
    app = package(work, "buyer", source, lib.name)
    (app / "api.json").write_text(json.dumps(invoke(app, "contract", "--entry", "First")))
    pack_dependency(lib, app)
    manifest = app / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))

    archive = work / "steps.vpkg"
    data = archive_files(archive)
    api = json.loads(data["interface.json"])
    (_, first), (_, second) = api["templates"]
    second["firstLine"] = first["firstLine"]
    replace_interface(archive, data, api)
    assert invoke(app, "run", "--entry", "main")["result"] == 3
    (app / "lib.vive").write_text(source.replace("Up as First", "Down as First"))
    invoke(app, "run", "--entry", "main", error="First.template changed")


def archive_fragments(work):
    lib = package(work, "counter", """pub fragment Update(place dst)
  expand Increment dst
pub fragment UpdateWith(place dst, syntax operation)
  expand operation dst
fragment Increment(place dst)
  dst = step(dst)
fn step(n:word) -> answer:word
  return n +% 1
fn read_0():word => 11
fn read_1():word => 12
fragment Add(place dst, syntax operation)
  dst +%= operation()
pub fragment Pair(place dst, syntax callback)
  static for op in [read callback]
    static for index in [0 1]
      static part := u8(index)
      expand Add(dst, {op}_{part})
codes pick = Low=5
pub codes Fees = Low=6
pub fragment Cost(place dst, syntax use, syntax pick)
  dst = pick::Low
  static for i in [1]
    static price := pick::Low + 5
    dst +%= price
  static for increment in [2]
    dst +%= increment
  if dst != 0
    bonus := 10
    dst +%= bonus
  expand use(dst, pick)
pub fragment AddCost(place dst, syntax use, syntax catalog)
  if dst != 0
    bonus := 2
    dst +%= bonus
  expand use(..)
type Lane = u8
type `byte-lane` = Lane
type Id<P> = P
pub fragment PairSum(place dst, syntax T, left:`byte-lane`[], right:Id<T>[])
  dst = word(left[0]) + word(right[0])
pub fragment Bind(place Lane, syntax T, syntax f, syntax y=0)
  f := fn(Lane:Id<Lane>, y:Id<T>) -> score:word
    score = word(Lane +% 1) +% word(y)
pub fragment UpdateRow(place rows, place dst)
  Lane:Lane := 255
  edit rows[0] as n -> bonus:Lane?
    if n == 2 return 9
    n +%= 2
    yield 255 +% 1
  dst = word(Lane +% 1) +% word(bonus)
pub family Steps(callback, fallback=callback)
  static for label operation in [literal Increment, supplied callback, forwarded fallback]
    static for kind apply in [selected operation, own Increment]
      fn step_{label}_{kind}():word
        n := 0
        expand apply n
        return n
""")
    app = package(work, "ledger", """import counter
type Lane = u16
type `byte-lane` = Lane
type Id<P> = P[2]
fragment Increment(place dst)
  dst = step(dst)
fn step(n:word) -> answer:word
  return n +% 10
fragment Charge(place dst, syntax catalog)
  dst +%= catalog::Low
instantiate counter.Steps(Increment)
fn read_0():word => 31
fn read_1():word => 32
pub fn main() -> result:word
  guard step_literal_selected() == 1, step_forwarded_selected() == 10
  guard step_supplied_selected() == 10, step_supplied_own() == 1
  total := 0
  expand counter.Update(total)
  expand counter.UpdateWith(total, Increment)
  sum := 0
  expand counter.Pair(sum, read)
  guard sum == 86
  expand counter.Cost(sum, Charge, counter.Fees)
  guard sum == 35
  expand counter.AddCost(sum, Charge, counter.Fees)
  guard sum == 43
  left:u8[1] := ..0
  right:Lane[1] := ..0
  left[0] = 7
  right[0] = 258
  expand counter.PairSum(sum, Lane, left[..], right[..])
  guard sum == 265
  expand counter.Bind(total, Lane, calculate)
  guard calculate(255,258) == 258
  rows:word[2] := [3,4]
  bonus := 42
  expand counter.UpdateRow(rows, sum)
  guard sum == 0, rows[0] == 5, bonus == 42
  return total
""", lib.name)
    assert invoke(app, "run", "--entry", "main")["result"] == 11
    pack_dependency(lib, app)
    assert invoke(app, "run", "--entry", "main", cache="cold")["result"] == 11


def archive_placements(work):
    header = """pub type Cell = bytes<u16be>
pub fragment Pair(place data, static first, static last, syntax format)
"""
    first = "  data.{format}[@first] = 513\n"
    last = "  data.{format}[@last] = 513\n"
    lib = package(work, "writer", header + first + last)
    app = package(work, "reader", """pub import writer (Pair,Cell)
pub fn stamp(edit data:mutbytes):word
  expand Pair(data, 0, 2, Cell)
  return 0
""", lib.name)
    (app / "api.json").write_text(json.dumps(invoke(app, "contract")))
    manifest = app / "vive.toml"
    manifest.write_text(manifest.read_text().replace("[package]", '[package]\ncontract="api.json"'))
    args = ("run", "--entry", "stamp", "--inputs", "hex:abab")
    # With Pair and stamp pinned, the trusted archive still controls write order.
    (lib / "lib.vive").write_text(header + last + first)
    pack_dependency(lib, app)
    observed = invoke(app, *args)
    assert observed["status"] == "err" and observed["mutableBytes"] == [[171, 171]]
    relay = """  expand Put(data, format, first)
  expand Put(data, format, last)
fragment Put(place dst, syntax layout, static offset)
  dst.{layout}[@offset] = 513
"""
    pack_dependency(package(work, lib.name, header + relay), app)
    observed = invoke(app, *args)
    assert observed["status"] == "err" and observed["mutableBytes"] == [[2, 1]]


def handler_scope(work):
    def prove(path):
        report = subprocess.check_output([ROOT / "core/.lake/build/bin/vive", "coverage", path, "go"])
        claims = json.loads(report)["exports"][0]["proofs"]
        for key in ("sourceProgram", "sourceFramed", "sourceEvaluation", "sourceResidentEdit", "sourceSlicePair"):
            assert claims[key]["status"] == "proved", (key, claims[key]["firstUnsupported"])

    client = """import recipes (Touch)

fn change(edit item:word)
  item += 10

fn visit(edit left right:mutslice<word>, edit size:word)
  size += 70

pub fn go():word
  let vec:buffer<word>
  buffer.init vec 2 ?
  using vec
  x := 3
  y := 4
  buffer.put vec x ?
  buffer.put vec y ?
  total := 0
  expand Touch(vec, total, change)
  return vec[0] * 100 + vec[1] + total
"""
    recipes = """fn change(edit item:word)
  item += 1

fn visit(edit left right:mutslice<word>, edit size:word)
  size += left.len + right.len
  slice.exchange left 0 size ?

fn score(n:word):word => n + 1

pub fragment Touch(place vec, place size, syntax caller)
  edit.call(change, vec, 0) ?
  edit.call caller vec 0 ?
  split.call visit vec 1 .. ?
  ranges.call(visit, vec, 0, 1, 1, 2, ..) ?
  size = score(size)
"""
    app = package(work, "gather", client)
    (app / "recipes.vive").write_text(recipes)
    # The two edits give 14. Exchanging with size twice leaves [16, 4] and size 2.
    assert invoke(app, "run", "--entry", "go")["result"] == 1607
    prove(app / "lib.vive")
    (app / "lib.vive").write_text(client.replace("expand Touch(vec, total, change)",
                                                 "edit.call(recipes.change, vec, 0) ?"))
    invoke(app, error="recipes.change")

    provider = package(work, "recipes", recipes)
    # Only the provider needs a child window. Both private spellings still collide.
    app = package(work, "use_recipes", client.replace("mutslice<word>", "word"), provider.name)
    assert invoke(app, "run", "--entry", "go")["result"] == 1607
    prove(app)
    # A warm client cannot substitute its own change after the provider renames the handler.
    (provider / "lib.vive").write_text(recipes.replace("fn change(", "fn renamed("))
    invoke(app, error="template's defining scope")
    (provider / "lib.vive").write_text(recipes)
    pack_dependency(provider, app)
    assert invoke(app, "run", "--entry", "go", cache="cold")["result"] == 1607
    (app / "lib.vive").write_text(client.replace("expand Touch(vec, total, change)",
                                                 "split.call recipes.visit vec 1 total ?"))
    invoke(app, error="recipes.visit")


def private_domain_diagnostic(work):
    provider = package(work, "limits", """domain Tiny = -7..=-2
pub fragment Read(place dst, n:Tiny=-2)
  dst = word.from_bits(n)
""")
    app = package(work, "measure", """import limits (Read)
domain Tiny = 0..=3
pub fn probe() -> out:word
  expand Read(out)
""", provider.name)
    invoke(app, error="limits@1/lib.vive::Tiny' has no bit width")


def private_constructor_lookup(work):
    provider = package(work, "hidden", "")
    app = package(work, "visible", """import hidden
record Item cell:word derive copy forget
variant Kind = Present cell:word | Missing derive copy forget
pub fn sample() -> value:word
  row := Item(7)
  kind:Kind := Present(row.cell)
  return row.cell +% kind.tag
""", provider.name)
    invoke(app)
    (provider / "lib.vive").write_text("fn Item(input:word):word => input +% 42\n"
                                        "fn Present(input:word):word => input\n")
    for cache in ("cache", "cold-constructor"):
        assert invoke(app, "run", "--entry", "sample", cache=cache)["result"] == 7


def public_signatures(work):
    source = """pub record StoreCell total:u32 derive copy forget
signature Delta(amount:u32=8)
pub signature Update(edit state(..):StoreCell, ..Delta)
pub signature Read(data:bytes)
pub signature Pair(..left:Read, ..right:Read)
pub fragment ReadTotal(place dst, item:StoreCell)
  dst = item.total
"""
    names = "Update, Pair, StoreCell as Remote"
    client = """record StoreCell time:word derive copy forget
fn update ..Update -> result:u32
  total += amount
  return total
fn select ..Pair -> data:bytes@right.data
  return right.data[..]
pub fn run() -> result:word
  state := Remote(7)
  return word(update(edit state))
"""
    lib = package(work, "groups", f"import left ({names}), right\n" + client)
    owner = lib / "owner.vive"
    owner.write_text(source)
    for side in ("left", "right"):
        (lib / f"{side}.vive").write_text("pub import owner (StoreCell, Update, Pair, Read, ReadTotal)\n")
    assert invoke(lib, "run", "--entry", "run")["result"] == 15
    owner.write_text(source.replace("amount:u32=8", "amount:u32=5"))
    assert invoke(lib, "run", "--entry", "run")["result"] == 12

    main = lib / "lib.vive"
    (lib / "other.vive").write_text("pub signature Update value:word\n")
    (lib / "right.vive").write_text("pub import other (Update)\n")
    main.write_text(f"import left ({names}), right (Update)\n" + client)
    invoke(lib, error="duplicate import selection 'Update'")
    main.write_text(f"import owner ({names}), right\n" + client)
    assert invoke(lib, "run", "--entry", "run")["result"] == 12
    main.write_text("pub import left (StoreCell as Inventory, Update, Pair, Read, ReadTotal)\n")
    report = invoke(lib, "signature", "--entry", "Update")
    update, = report["templates"]
    assert update["parameters"] == [{"name": "state", "type": "Inventory", "mode": "edit", "opens": []},
                                     {"name": "amount", "type": "u32", "mode": "read", "default": "5"}]
    archive = work / "groups.vpkg"
    invoke(lib, "pack", "-o", archive)
    shutil.rmtree(lib)
    assert invoke(archive, "signature", "--entry", "Update") == report
    total, = invoke(archive, "signature", "--entry", "ReadTotal")["templates"]
    assert total["parameters"][1]["type"] == "Inventory"
    client = "import groups (Update, Pair, Inventory as Remote)\n" + client
    app = package(work, "use_groups", client)
    with (app / "vive.toml").open("a") as f:
        f.write('groups={artifact="../groups.vpkg"}\n')
    assert invoke(app, "run", "--entry", "run")["result"] == 12
    main = app / "lib.vive"
    main.write_text(client.replace("return right.data[..]", "return left.data[..]"))
    invoke(app, error="must derive from")
    main.write_text("import groups\nfn use ..groups.Delta -> result:word\n  return amount\n")
    invoke(app, error="unknown signature 'groups.Delta'")
    main.write_text("import groups (Pair)\nfn use ..Pair left:word -> result:word\n  return left\n")
    invoke(app, error="duplicate input name 'left'")

    # Discovery and import must agree on the keys in a published catalog.
    payload = archive_files(archive)
    main.write_text(client)
    for key, problem in [("xxRead", "invalid package template key"), ("..Update", "conflicting package declaration")]:
        api = json.loads(payload["interface.json"])
        root, = api["logical"].values()
        exports = root["templates"]
        row = next(item for item in api["templates"] if item[0] == exports["..Read"])
        exports["..Read"] = row[0] = exports.get(key, key)
        replace_interface(archive, payload, api)
        invoke(archive, "signature", "--entry", "Read", error=problem)
        invoke(app, error=problem)

    # Review the effect of the packed definition's current rows.
    api = json.loads(payload["interface.json"])
    definition = next(f for _, f in api["templates"] if f["statements"])
    definition["body"] = ["  return 15"]
    replace_interface(archive, payload, api)
    changed, = invoke(archive, "signature", "--entry", "ReadTotal")["templates"]
    assert changed["effects"] == [{"exit": "return"}]

    for header, body, problem in [
        (definition["headerText"], "  expand Read_{item}(dst)", "complete fragment name"),
        ("pub fragment ReadTotal(place dst, syntax mark=::)", "  dst = 3", "expected a name or literal"),
        ("pub fragment ReadTotal(place dst, static n=3??)", "  dst = 3", "remove '?' from this template input"),
    ]:
        definition.update(headerText=header, body=[body])
        replace_interface(archive, payload, api)
        invoke(archive, "signature", "--entry", "ReadTotal", error=problem)
        invoke(app, error=problem)

    # Both files import each other. The groups first form an acyclic chain.
    files = package(work, "mutual_groups", "import a (First)\npub fn read ..First -> result:word\n  return value\n")
    (files / "a.vive").write_text("import b (Second)\npub signature First ..Second\npub signature Base value:word\n")
    b = files / "b.vive"
    b.write_text("import a (Base)\npub signature Second ..Base\n")
    invoke(files)
    b.write_text("import a (First)\npub signature Second ..First\n")
    invoke(files, error="cyclic signature")
    b.write_text("pub signature Second ..Late\npub signature Late value:word\n")
    invoke(files, error="unknown signature")

    # An opening keeps the defining file's layout in either signature form.
    lib = package(work, "wire", """type Cell = bytes<u16be>
packed Packet items:u16be
pub signature Input(src(Cell):bytes)
pub signature Read(src.Packet.items:bytes) -> n:word
pub type Lane = u8
pub signature Next(x:Lane):Lane
""")
    app = package(work, "reader", """import wire (Input, Read)
pub import wire (Next as Step)
type Cell = bytes<u16le>
fn group(..Input):word => Cell[0]
fn whole:Read => items[0]
pub fn read(data:bytes):word
  return group(data) *% 1000000 +% whole(data) *% 1000 +% data.Cell[0]
""", "wire")
    args = ("run", "--entry", "read", "--inputs", "hex:0102")
    assert invoke(app, *args)["result"] == 258258513
    signature = invoke(app, "contract", "--entry", "Step")["Step"]["signature"]
    lane, = signature["referencedTypes"]
    assert signature["parameters"][0]["type"] == signature["success"][0]["type"] == lane
    assert signature["frame"]["entry"] == ["x:" + lane, "?:" + lane]
    pack_dependency(lib, app)
    assert invoke(app, *args)["result"] == 258258513
    assert invoke(app, "contract", "--entry", "Step")["Step"]["signature"] == signature


def quoted_import_calls(work):
    provider = package(work, "row-kit", """pub fn seed() -> row:word => 5
pub fragment `count-rows`(place row)
  row = row +% 3
""", module="layout")
    worker, = invoke(provider, "signature", "--entry", "layout.seed")["signatures"]
    template, = invoke(provider, "signature", "--entry", "layout.count-rows")["templates"]
    seed = {c["form"]: c["text"] for c in worker["calls"]}
    count = {c["form"]: c["text"] for c in template["calls"]}
    assert seed["import"] == count["import"]
    caller = package(work, "rows", f"""{seed['import']}
pub fn probe():word
  {seed['binding']}
  {count['expand']}
  return row
""", "row-kit")
    assert invoke(caller, "run", "--entry", "probe")["result"] == 8


def grouped_imports(work):
    provider = package(work, "gauges", """record Count value:u8 derive copy forget
pub frame State data:word count:Count
pub proc step(delta:word, %State) ok(delta, %State) err(delta, %State)
  data +%= delta
proc again(delta:word, %State) ok(delta, %State) err(delta, %State)
  invoke step(..)?
  count.value +%= 1
pub frame Sample count:u16
pub proc sample(%Sample)
  count +%= 2
pub family Counts T
  frame Pair first:Count second:T anchored:vacant Count:vacant
  pub proc tick(%Pair)
    first.value +%= 1
    second.other +%= 2
  pub proc pair(left:T,right:Count) ok = err =
    locals selected:ref<Count>
    ref.local selected right
    return ok
  end
pub fragment Apply(place delta, syntax members)
  invoke again(.., members)?
""")
    client = """import gauges (State, Sample, step, sample, Apply, Counts)
record Count other:u16 derive copy forget
instantiate Counts Count
pub proc update(count:word, %State) ok(count, %State) err(count, %State)
  invoke step(count, ..)?
  expand Apply(count, %State)
pub proc both(%State, count:word, %Sample) ok(%State,count,%Sample) err(=) !{spawn}
  invoke parallel step(count, %State) | sample(%Sample)?
"""
    app = package(work, "measurement", client, provider.name)
    frame = invoke(provider, "contract")["step"]["frame"]
    assert frame["logical"]["formals"] == [["delta", "place"], ["%State", "place"]]
    invoke(app)
    pack_dependency(provider, app)
    invoke(app, cache="cold")
    source = app / "lib.vive"
    forged = """import gauges (State as Meter, Apply, step)
pub fn forge(seed:word):word
  data := 7
  count := 0
  expand Apply(seed, %Meter)
  return data
"""
    source.write_text(forged)
    invoke(app, error="unbound frame")
    # Individual places still need the provider's field identities.
    source.write_text(forged.replace("expand Apply(seed, %Meter)", "invoke step(seed, data, count)?"))
    invoke(app, error="frame mismatch")


def owned_members(work):
    provider = package(work, "charges", """pub frame Coin fee:u16
pub policy fn debit<T:integer>(edit total:word,edit fee:T)
  total +%= 1
fn charge(edit total:word,edit fee:u16)
  total +%= word(fee)
  fee +%= 10
bind debit<u16> charge
pub method pay<T>(%Coin) ok = err =
pub proc topUp(%Coin)
  fee +%= 10
frame Notes fee:u16
proc present<T>(%Notes)
  invoke pay<T>(%Notes)?
pub fn lend<T>(n:u16):word
  fee := n
  invoke pay<T>(fee)?
  invoke present<T>(fee)?
  return word(fee)
""")
    app = package(work, "accounts", """import charges (Coin,debit,pay,topUp,lend)
record Wallet n:word derive copy forget
proc forward(%Coin)
  invoke topUp(%Coin)?
bind pay<Wallet> forward
pub fn through(seed:word):word => lend<Wallet>(u16(seed))
frame Rate fee:u16
proc collect(edit total:word,%Rate)
  invoke debit(edit total,%Rate)?
  cash:word[1] := ..0
  invoke debit(edit cash[0],edit fee)?
  total +%= cash[0]
pub fn bill(seed:word):word
  total := 0
  fee := u16(seed)
  invoke collect(edit total,fee)?
  return total *% 100 +% word(fee)
""", provider.name)
    assert invoke(app, "run", "--entry", "bill", "--inputs", "7")["result"] == 2427
    # The issuer supplies an ordinary slot and a member of another frame it owns.
    assert invoke(app, "run", "--entry", "through", "--inputs", "7")["result"] == 27
    # A specialization cannot require a frame identity for the ordinary fee slot.
    source = provider / "lib.vive"
    valid = source.read_text()
    source.write_text(valid.replace("fn charge(edit total:word,edit fee:u16)",
                                    "proc charge(edit total:word,%Coin) ok(=) err(=)"))
    invoke(app, "run", "--entry", "bill", "--inputs", "7", error="different frame field identity")
    source.write_text(valid)
    pack_dependency(provider, app)
    invoke(app)
    # An importer cannot lend a provider's private field as an ordinary slot.
    (app / "lib.vive").write_text("""import charges (Coin as Rate, debit)
pub proc collect(edit total:word,%Rate)
  invoke debit<u16>(edit total,%Rate)?
""")
    invoke(app, error="frame mismatch")


def frame_origin_diagnostic(work):
    provider = package(work, "fees", """pub frame Fee n:word
  expose n
pub fn inspect(x:&word):word => word(x)
""")
    app = package(work, "payer", """import fees (Fee as Rate, inspect)
pub proc relay(%Rate, out?:word) ok(=,out) err(=)
  out = inspect(&n)
""", "fees")
    for packed in (False, True):
        if packed:
            pack_dependency(provider, app)
        message = invoke(app, error="S_FRAME_ORIGIN: [S-FRAME-001, semantic]")
        assert "lib.vive:3:18:" in message and "Copy its value to a local" in message, message
        assert "fees@1/lib.vive:3: note:" in message and "parameter 'x'" in message, message
        assert "fees@1/lib.vive:1: note:" in message, message


def scoped_frames(work):
    source = """pub frame State n:word
  state live n
pub proc step(%State)
  n +%= 1
"""
    left = package(work, "left", source + """pub signature Ready(%State.live)
pub family Relay name
  pub proc name:Ready
    invoke step(%State)?
pub family Pair name marker
  pub proc name(%State, %marker)
    invoke step(%State)?
  proc raw(%State,%marker) ok = err =
    call step %State ?
    return ok
  end
""")
    right = package(work, "right", source, module="meter")
    # A sibling can keep a private type with the frame's name. Publishing
    # both would let one selection bind two different declarations.
    manifest = right / "vive.toml"
    manifest.write_text(manifest.read_text().replace('["lib.vive"]', '["lib.vive", "row.vive"]'))
    row = right / "row.vive"
    definition = "record State n:word derive copy forget\n"
    row.write_text("pub " + definition)
    invoke(right, error="conflicts with a frame")
    row.write_text(definition)
    frame, = invoke(right, "interface")["contracts"]["vocabulary"]
    assert frame[2] == [["state", "live", "n"]]
    client = """import left (State as First, step, Relay, Pair), right.meter as right
frame State n:word
instantiate Relay bridge
instantiate Pair joined State
pub proc advance(%First, %right.State.live)
  invoke step(%First)?
  invoke bridge(%First)?
  invoke right.step(..)?
"""
    app = package(work, "both", client, "left", "right")
    invoke(app)
    pack_dependency(left, app)
    pack_dependency(right, app)
    invoke(app, cache="cold")
    # Reexport a worker and rename its storage. The old spelling now
    # selects a different layout, even though it has the same fields.
    (app / "lib.vive").write_text("pub import right.meter (step, State as Buffer)\npub frame State n:word\n")
    api = invoke(app, "interface")
    names = api["modules"]["both@1/"]["nominals"]
    assert frame[1][1] == names["Buffer"] and frame in api["contracts"]["vocabulary"]
    step, = invoke(app, "signature", "--entry", "step")["signatures"]

    def advance(signature, extra=""):
        calls = {c["form"]: c["text"] for c in signature["calls"]}
        return f"""{calls['import']}
{extra}pub proc advance(%both.Buffer)
  {calls['explicit']}
  return
  refused:
  fail
"""

    caller = package(work, "relay", advance(step), "both")
    invoke(caller)
    assert step["frame"]["entry"] == ["%Buffer"]

    # Only the worker crosses this edge. The displayed both.Buffer
    # must not be read as a state of the unrelated local frame both.
    (caller / "lib.vive").write_text("pub import both as provider (step)\npub frame both n:word\n")
    step, = invoke(caller, "signature", "--entry", "step")["signatures"]
    # Bind the original storage through a second import and use the
    # suggested call. State has identical fields but a different owner.
    source = advance(step, "import both\n")
    buyer = package(work, "wallet", source, "relay", "both")
    invoke(buyer)
    (buyer / "lib.vive").write_text(source.replace("%both.Buffer", "%both.State"))
    invoke(buyer, error="unbound frame")

    (app / "lib.vive").write_text(client.replace("step(%First)", "step(%right.State)"))
    invoke(app, error="frame mismatch")
    (app / "lib.vive").write_text("pub proc hidden(%State)\n  return\n")
    invoke(app, error="unknown frame 'State'")

    # Replay a packed provider that issued the same key to both siblings.
    archive = work / "right.vpkg"
    payload = archive_files(archive)
    api = json.loads(payload["interface.json"])
    rows = {d["header"]["words"][0]: d for h in api["headers"] for d in h["declarations"]}
    rows["record"]["exported"] = True
    rows["record"]["header"]["words"][1] = rows["frame"]["header"]["words"][1]
    replace_interface(archive, payload, api)
    (app / "lib.vive").write_text(client)
    invoke(app, error="conflicts with a frame")


def hidden_slots(work):
    lib = package(work, "loans", "pub import owner (Entry, Inputs as Ports, Choose, Decide, Save, choose, save)\n")
    (lib / "owner.vive").write_text("""pub record Entry value:word
pub frame Inputs a:&Entry b:&Entry saved:vacant
  state live a b
pub signature Decide(%Inputs.live, side:word, result?:&word@a|b)
pub signature Choose(%Inputs.live, side:word, result:vacant) ok(=,result:&word@a|b) err(=)
opaque record Saved anchored Entry index:word
record Reason code:word
frame Cache a:&Entry saved:vacant detail:vacant
  state ready a
pub signature Save(%Cache.ready) ok(=,saved:Saved@a) err(=,detail:Reason)
pub proc save:Save
  if a.value == 0
    detail = Reason(1)
    fail
  saved = Saved(0)
pub proc choose:Choose
  left := &a.value
  picked := if side == 0 then left else &b.value
  result = picked
""")
    client = """import loans as q (Ports as Pair)
frame Inputs a:word b:word
pub proc relay:q.Choose
  invoke q.choose(%Pair,side,result)?
pub proc decide:q.Decide ok(=,result) err(=)
  invoke q.choose(..)?
pub proc save:q.Save
  invoke q.save(..)?
"""
    app = package(work, "borrowed", client, "loans")
    for cache in ("source", "packed"):
        if cache == "packed":
            pack_dependency(lib, app)
        invoke(app, cache=cache)
        rows = invoke(app, "signature", cache=cache)["signatures"]
        slots = {row["name"]: row for row in rows}
        for name in ("relay", "decide"):
            assert slots[name]["success"][0]["type"] == "ref<word>@a|b"
        saved = slots["save"]["frame"]
        assert saved["entry"] == ["%loans@1/owner.vive::Cache.ready"]
        assert "saved:loans@1/owner.vive::Saved@a" in saved["ok"]
        assert "detail:loans@1/owner.vive::Reason" in saved["err"]
    source = app / "lib.vive"
    source.write_text(client.replace("ok(=,result)", "ok(=,result:&word@a|b)"))
    invoke(app, error="wrong loan origin")
    source.write_text(client.replace("ok(=,result)", "ok(=,result,saved:&word@a)"))
    invoke(app, error="private field 'saved'")
    source.write_text(client.replace("invoke q.choose(%Pair,side,result)?", "result = &a.value"))
    invoke(app, error="unknown place 'a.value'")
    source.write_text("""pub frame Left a:bytes
pub frame Right a:bytes
pub signature Ambiguous(%Left,%Right,out?:bytes@a) ok(=,out) err(=)
""")
    invoke(app, error="ambiguous private field 'a'")


def whole_signatures(work):
    lib = package(work, "contracts", "pub import owner (P as Code, Add, Choose, Echo, Generic)\n")
    (lib / "owner.vive").write_text("""pub domain P = 3..=12
signature Delta(n:u16=8)
pub signature Add(..Delta) -> count:u16, fee:u8=2 ! code:u8
signature Input(n:P)
pub signature Choose(..Input, out?:P) ok(=,out:P) err(n:P)
pub signature Echo<T> cold(x:T):T
places<T> data:T
pub signature Generic<T:integer>(data) -> answer:T
""")
    client = """import contracts as q (Choose)
domain P = 0..=2
type T = u16
fn add:q.Add
  if n == 0 fail 7
  return n
proc choose:Choose
  out = n
fn echo:q.Echo => x
fn copy:q.Generic => data
signature Slots(n y?:word)
proc pick:Slots ok(n,y) err(n)
  y = n
pub fn typed():word => pick(copy<word>(70000))
pub fn run():word
  count, fee := add()
  return word(count) + word(fee) + word(choose(echo<q.Code>(q.Code(7))))
"""
    app = package(work, "use_contracts", client, "contracts")
    assert invoke(app, "run", "--entry", "run")["result"] == 17
    assert invoke(app, "run", "--entry", "typed")["result"] == 70000
    report = invoke(lib, "signature")
    add, choose, echo, generic = report["templates"]
    assert generic["frame"]["ok"] == ["data:T", "answer:T"]
    assert add["result_defaults"] == {"fee": "2"} and add["failure"] == [{"name": "code", "type": "u8"}]
    assert choose["frame"]["entry"] == ["read n:Code", "out?:Code"]
    assert choose["calls"][-1]["text"] == "proc worker:contracts.Choose"
    assert echo["cold"] and echo["type_params"] == ["T"]
    pack_dependency(lib, app)
    assert invoke(work / "contracts.vpkg", "signature") == report
    assert invoke(app, "run", "--entry", "run", cache="packed")["result"] == 17
    assert invoke(app, "run", "--entry", "typed", cache="packed")["result"] == 70000
    (app / "lib.vive").write_text("import contracts\nfn split(..contracts.Add):u16 => n\n")
    invoke(app, error="expected a nonempty signature with inputs only")

    invalid = package(work, "invalid", "pub signature Bad<T:invalid>(x:T):T\n")
    invoke(invalid, "pack", "-o", work / "invalid.vpkg", error="unknown bound 'invalid'")
    for exits in (":word()", ":bytes@(src)", " ok(src:bytes@(src)) err(=)", " ok(=) err(src:word())"):
        (invalid / "lib.vive").write_text(f"pub signature Bad(src:bytes){exits}\n")
        invoke(invalid, "pack", "-o", work / "invalid.vpkg", error="invalid name")


def family_signatures(work):
    source = """pub import items (Defaults, Cell as Base)
instantiate Defaults
signature Group(n:word=2)
pub family Build worker
  record Cell other:u8 derive copy forget
  signature Cell(n:word=8)
  pub fn worker:Whole => word(item) +% n
  signature Increment<T>(value:T):T
  pub fn bump<T:integer>():word
    f := fn:Increment => value +% 1
    return word(f(255))
pub fragment Read(place out, syntax arg)
  f := fn:Whole => word(item) +% n
  out = f(arg)
"""
    lib = package(work, "factory", source)
    (lib / "items.vive").write_text("""pub record Cell item:u8 derive copy forget
signature Group(n:word=4)
pub family Defaults
  signature Whole(x(..):Cell, ..Group) -> result:word
""")
    client = """import factory (Build, Base, Read)
type T = u8
signature Whole(n:word=7) -> result:word
instantiate Build picked
pub fn run() -> direct nested lifted:word
  step := bump<word>()
  cell := Base(5)
  expand Read(nested, cell)
  return picked(cell), nested, step
"""
    app = package(work, "use_factory", client, "factory")
    entry = ("run", "--entry", "run")
    (lib / "lib.vive").write_text(source.replace("instantiate Defaults\n", "") + "instantiate Defaults\n")
    invoke(app, error="unknown signature 'Whole'")
    (lib / "lib.vive").write_text(source)
    assert invoke(app, *entry)["result"] == [9, 9, 256]
    invoke(lib, "pack", "-o", work / "factory.vpkg")
    shutil.rmtree(lib)
    manifest = app / "vive.toml"
    manifest.write_text(manifest.read_text().replace('"../factory"', '{artifact="../factory.vpkg"}'))
    assert invoke(app, *entry, cache="cold")["result"] == [9, 9, 256]
    (app / "lib.vive").write_text("import factory\npub fn leak:factory.Whole => n\n")
    invoke(app, error="unknown signature 'factory.Whole'")


def static_types(work):
    source = """type Width = u16
record Pair<K> offered:K provider:word
type Cell<K> = Pair<K>
pub type Identity<K> = K
static table Keys
  offered
static table Fields
  offered 0
codes `Labels` = refused=7
pub family Declare Incoming
  codes `Original-labels` columns slot:u8<`Labels`>
    Entry refused
  record Cell ..Fields:word ..{Incoming}:word derive copy forget
  static for source in [Cell]
    static table `Fields` =
      static for label i in source(..)
        (label,i)
  static codes `Labels`
    static for label i in Fields
      label=i
  variant Reply
    Accept ..Keys:word
    Decline ..{Incoming}:word
    derive copy forget
pub family Measure number product
  static codes Own
    static for field i in Cell(..)
      field=i
  static table Client =
    static for (field, i) in product(..)
      (field, i)
  pub fn size<Width,Cell>():word
    static bits := number.bit_width
    total:word := bits +% Own::provider
    static for field in product(..)
      total = total +% 1
    static for name i in Client
      total = total +% i
    if 0 in [word(number(255) +% 1),17] return total
    return 0
"""
    lib = package(work, "measure", source)
    app = package(work, "client", """import measure (Declare, Measure, Identity)
type Width = u8
codes Keys = refused
instantiate Declare Keys
instantiate Measure Width Cell
type Layout = Identity<Cell>
static for field in Layout(..)
  fn read_{field}():word => size<word,word>()
pub fn test():word
  value := Reply.Decline(read_refused())
  match value
    Accept(..) => return offered
    Decline(..) => return refused +% Labels::refused +% `Original-labels`::Entry.slot
""", lib.name)
    (lib / "lib.vive").write_text(source.replace("number.bit_width", "Width.bit_width"))
    invoke(app, error="expected a constant word expression")
    (lib / "lib.vive").write_text(source.replace("record Pair", "opaque record Pair"))
    invoke(app, error="unknown record 'Cell'")
    (lib / "lib.vive").write_text(source + """family Late
  record Early ..Future:word
  codes Future = label
instantiate Late
""")
    invoke(app, error="unknown table or code family 'Future'")
    (lib / "lib.vive").write_text(source)
    assert invoke(app, "run", "--entry", "test")["result"] == 20
    pack_dependency(lib, app)
    assert invoke(app, "run", "--entry", "test", cache="cold")["result"] == 20

    # An older supplier could leave a catalog selector in a stored table.
    archive = work / "measure.vpkg"
    payload = archive_files(archive)
    api = json.loads(payload["interface.json"])
    row, = (row for h in api["headers"] for d in h["declarations"]
            if d["header"]["words"][:2] == ["static", "table"]
            for row in d["body"] if row["words"] == ["offered", "0"])
    row["words"][1] = "Labels::refused"
    replace_interface(archive, payload, api)
    invoke(app, "run", "--entry", "test", cache="cold", error="Repack")


def generated_dimensions(work):
    # Issued is a private element type and a generated code family.
    source = """codes Lane = First=7 Last=8 Third=9
type Issued = u8
codes Issued = Shared Other
pub family Grid(Name,Width)
  codes Issued = Local
  pub record Name
    source:u8[Lane::*.len]
    reply:u8[Width::*.len]
  pub type RowSize = array<u8,(
Lane::First +
Width::First)>
  pub fn extent():word => sizeof<u8[Lane::*.len + Width::*.len + Issued::*.len]>()
  pub fn agree_fields(row:Name):word => shape(row.source,row.reply)
  proc shape(
    x:array<Issued,Lane::*.len>
    y:array<u8,Width::*.len> n?:word) ok = n err =
    type.size n array<u8,Lane::*.len + Width::*.len>
    return ok
  end
  pub proc physical in n?:word ok = n err =
    type.size n array<Issued,(
      Lane::*.len + Width::*.len + Issued::*.len)>
    return ok
  end
"""
    lib = package(work, "issuer", source)
    app = package(work, "client", """import issuer (Grid)
codes Lane = First=2 Last=3
type Issued = u16
type Local = u8[Lane::*.len]
instantiate Grid(Row,Lane)
pub fn size() -> row member total octets:word
  return sizeof<Row>(), sizeof<RowSize>(), extent(), physical()
""", lib.name)
    assert invoke(app, "run", "--entry", "size")["result"] == [5, 9, 6, 6]
    definition = lib / "lib.vive"
    definition.write_text(source.split("\n", 1)[1])
    invoke(app, error="template's defining scope")
    definition.write_text(source.replace("First=7 Last=8 Third=9", "First=5"))
    assert invoke(app, "run", "--entry", "size")["result"] == [3, 7, 4, 4]
    pack_dependency(lib, app)
    assert invoke(app, "run", "--entry", "size", cache="cold")["result"] == [3, 7, 4, 4]


def generated_columns(work):
    source = """codes Ink = Red=2 Blue=5
codes Kind = Low=8 High=9
codes Glyph columns text:bytes
  Prefix "-"
  Mark "a"
pub family Swatch turn Name Book Letter
  static if turn == 0
    variant Kind = Low | High derive copy forget
    pub record Legend ..`Glyph`:u8 derive copy forget
    pub codes Name columns left:u8<`Ink`>=.. right:u8<Book> first:u8=Ink::Red next:u8=Book::Red kind:u8<`Kind`>
      (Red Blue) Blue High
    pub static codes Pairs columns text:bytes source:u8 arg:u8 empty:u8=`Ink`::[]
      static for book in [Ink]
        static for offered in [Book]
          (Red Blue) (.. ..Glyph.text Letter::Mark.text) book::Red offered::Blue
          Solo (Letter::Mark.text `Glyph`::Mark.text ..`Glyph`.text) book::Red offered::Blue
  static else
    codes Provider columns n:u8<Kind>
      Key High
    record Banner cells:u8[Kind::High]
    pub fn provider_rank():word => Kind::High
"""
    lib = package(work, "palette", source)
    app = package(work, "client", """import palette (Swatch)
codes Ink = Red=10 Blue=11
codes Glyph columns text:bytes
  Mark "xy"
static for turn in [0 1]
  instantiate Swatch turn Shade Ink Glyph
static for (name,l,r,a,b,k) in Shade
  fn cost_{name}():word => l + r + a + b + k
pub fn selected() -> size runtime staticValue pair spelling:word
  guard provider_rank() == 9 && Provider::Key.n == 9 && sizeof<Banner>() == 9
  colors := Pairs::Red.source * 100 + Pairs::Blue.arg
  guard Pairs::Solo.source * 100 + Pairs::Solo.arg == colors
  guard sizeof<Legend>() == 2 && Pairs::Solo.text[2] == 97
  guard Pairs::Solo.text[3] == Pairs::Blue.text[4] && Pairs::Solo.empty == 0
  letters := Pairs::Red.text.len * 100 + Pairs::Blue.text[4]
  return sizeof<u8[Shade::Blue.left]>(), Shade::Red.next, cost_Blue(), colors, letters
""", lib.name)
    assert invoke(app, "run", "--entry", "selected")["result"] == [5, 10, 29, 211, 745]
    definition = lib / "lib.vive"
    definition.write_text(source.replace("first:u8", "first:f64"))
    invoke(app, error="expected a decimal f64")
    definition.write_text(source.split("\n", 1)[1])
    invoke(app, error="unknown code 'Ink::Red'")
    definition.write_text(source.replace("Red=2 Blue=5", "Red=3 Blue=7").replace('Prefix "-"', 'Prefix "++"'))
    assert invoke(app, "run", "--entry", "selected")["result"] == [7, 10, 32, 311, 843]
    pack_dependency(lib, app)
    assert invoke(app, "run", "--entry", "selected", cache="cold")["result"] == [7, 10, 32, 311, 843]


def supplied_columns(work):
    header = """import rows (Index as Peer)
codes Index = A=2
pub family Make(name,book,earlier=book)
  static codes Cell columns x y z:u8
"""
    nested = """    static for catalog in [Peer]
      static for mine in [catalog]
        First book::A Index::A mine::A
"""
    worker = """  static for (_,u,v,w) in Cell
    pub fn {name}(edit out:mutbytes,i:word):word
      out.u8[@u] = 71
      out.u8[@v] = 83
      out.u8[@w] = 97
      return 100 *% Cell::x[i] +% 10 *% Cell::y[i] +% Cell::z[i]
"""
    source = header + nested + worker
    lib = package(work, "writer", source)
    (lib / "rows.vive").write_text("pub codes Index = A=3\n")
    app = package(work, "client", "import writer (Make)\ncodes Index = A=1\ninstantiate Make(probe, Index)\n", lib.name)
    args = ("run", "--entry", "probe", "--inputs", "hex:aabbccdd", "0")
    expected = {"status": "ok", "result": 123, "mutableBytes": [[170, 71, 83, 97]]}
    assert invoke(app, *args) == expected
    rows = lib / "lib.vive"
    rows.write_text(source.replace("First book::A", "First earlier::A"))
    assert invoke(app, *args) == expected

    # One tuple supplies two catalogs from different files.
    resolved = header + """    static for (middle,last) in [(Index,Peer)]
      First book::A middle::A last::A
""" + worker
    rows.write_text(resolved)
    assert invoke(app, *args) == expected
    rows.write_text(resolved.replace("codes Index", "codes Catalog = A=0\ncodes Index")
                    .replace("First book::A", "First Catalog::A"))
    assert invoke(app, *args) == {"status": "ok", "result": 23, "mutableBytes": [[71, 187, 83, 97]]}
    assembled = resolved.replace("codes Index", "codes Base_Tag = A=1\ncodes Index").replace(
        "      First book::A", "      static for prefix in [Base]\n        First {prefix}_Tag::A")
    for name in ("{prefix}_Tag", "Base_Tag", "`Base_Tag`"):
        rows.write_text(assembled.replace("{prefix}_Tag", name))
        assert invoke(app, *args) == expected
    rows.write_text(resolved.replace("(middle,last)", "(middle,middle)"))
    invoke(app, error="expected distinct static columns")
    rows.write_text(source.replace("    static for catalog", "\n" * 10 + "    static for catalog"))
    pack_dependency(lib, app)
    assert invoke(app, *args, cache="cold") == expected
    caller = app / "lib.vive"
    caller.write_text(caller.read_text().replace("Index", "vvlocal_Choice"))
    assert invoke(app, *args) == expected


def column_dimensions(work):
    source = """codes Shape columns cells:u8
  Pair 2
pub signature Args(v:u8[Shape::Pair.cells])
pub family Reader name
  pub fn {name}(v:u8[Shape::Pair.cells]):word => word(v[1])
"""
    lib = package(work, "layout", source)
    app = package(work, "client", """import layout (Args, Reader)
codes Shape columns cells:u8
  Pair 3
  fn 0
instantiate Reader pick
fn through(..Args):word => pick(v)
pub fn count():word
  Shape:u8[1] := [5]
  data:u8[Shape::Pair.cells] := [4,5,6]
  return through([7,42]) + sizeof<u8[Shape::Pair.cells]>() + Shape::fn + word(data[Shape.len])
""", lib.name)
    # The provider supplies two cells, the client supplies three and
    # the final index reads the local array's length, one.
    assert invoke(app, "run", "--entry", "count")["result"] == 51
    definition = lib / "lib.vive"
    definition.write_text(source.replace("Pair 2", "Pair 3"))
    invoke(app, error="requires 3 positional elements")
    definition.write_text(source)
    pack_dependency(lib, app)
    assert invoke(app, "run", "--entry", "count", cache="cold")["result"] == 51


def first_publication(work):
    provider = package(work, "catalog", "signature Options(n:word=8)\n")
    api = package(work, "shelf", "", provider.name)
    body = """import helpers (Options), shelf
fn picked(..Options):word => n
pub fn read():word => picked()
"""
    app = package(work, "reader_client", body, api.name)
    (app / "helpers.vive").write_text("pub import fallback (Options)\n")
    (app / "fallback.vive").write_text("pub signature Options(n:word=3)\n")
    assert invoke(app, "run", "--entry", "read")["result"] == 3
    (provider / "lib.vive").write_text("pub signature Options(n:word=8)\n")
    (api / "lib.vive").write_text("pub import catalog (Options)\n")
    for cache in ("cache", "cold-publication"):
        assert invoke(app, "run", "--entry", "read", cache=cache)["result"] == 3
    (app / "lib.vive").write_text(body.replace("helpers (Options), shelf", "shelf (Options)"))
    assert invoke(app, "run", "--entry", "read")["result"] == 8


def issued_workers(work):
    source = """pub family Make(name,amount)
  pub fn {name}(fee:word=amount):word => fee
instantiate Make(Left,4)
instantiate Make(Right,4)
"""
    lib = package(work, "issuer", source)
    app = package(work, "buyer", "pub import issuer (Left)\npub fn probe():word => Left()\n", "issuer")
    (app / "api.json").write_text(json.dumps(invoke(app, "contract", "--entry", "Left")))
    manifest = app / "vive.toml"
    config = manifest.read_text().replace("[package]", '[package]\ncontract="api.json"')
    manifest.write_text(config.replace('"../issuer"', '{artifact="../issuer.vpkg"}'))
    image = work / "issuer.vpkg"
    for worker in ("Right", "Left"):
        (lib / "lib.vive").write_text(source.replace(f"{worker},4", f"{worker},3"))
        invoke(lib, "pack", "--body", "*", "-o", image)
        payload = archive_files(image)
        api = json.loads(payload["interface.json"])
        # Declaration order cannot change which default belongs to Left.
        api["headers"][0]["declarations"].reverse()
        replace_interface(image, payload, api)
        if worker == "Right":
            assert invoke(app, "run", "--entry", "probe")["result"] == 4
            api["headers"][0]["declarations"][0] = None
            replace_interface(image, payload, api)
            invoke(app, "run", "--entry", "probe", error="Missing declaration")
        else:
            invoke(app, "run", "--entry", "probe", error="Left.frame changed")


def table_dependencies(work):
    color = """fn bias(i:word) -> n:word
  guard i < {limit}
  return i
pub fn shade(i:word):word => bias(i)
pub fn spare(i:word):word => i +% {offset}
"""
    provider = package(work, "shades", color.format(limit=8, offset=1))
    app = package(work, "paint", """import shades (shade, spare)
fragment Tint k
  return shade(k)
pub fn paint(i:word) -> n:word
  tabulate 4
  expand Tint i
fn trim(i:word):word => spare(i)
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
    run(archive_placements)
    run(static_types, packed_callback_grant)
    run(private_mapper_import, public_templates, fragment_lookups, packed_selection, archive_fragments, handler_scope, private_domain_diagnostic,
        private_constructor_lookup, public_signatures,
        quoted_import_calls, grouped_imports, owned_members, frame_origin_diagnostic, scoped_frames, hidden_slots, whole_signatures, family_signatures, generated_dimensions,
        generated_columns, supplied_columns, column_dimensions, first_publication, issued_workers, fixed_defaults, dimension_defaults, table_dependencies)
