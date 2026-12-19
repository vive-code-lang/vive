"""Navigate a shared contract to its implementation and check unsaved changes."""
from io import BytesIO
from pathlib import Path
import shutil
import subprocess
import tempfile
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lsp import SERVER, HERE, at, message, replies


def main(project):
    shutil.copytree(HERE.parent / "packages/mixed", project)

    def doc(name):
        return {"uri": (project / (name + ".vive")).as_uri()}

    def location(name, row, text, field):
        col = text.index(field)
        return {**doc(name), "range": {"start": at(row, col), "end": at(row, col + len(field))}}

    def open_file(name, text=None, version=1):
        text = text or (project / (name + ".vive")).read_text()
        return message("textDocument/didOpen", {"textDocument": {**doc(name), "languageId": "vive", "text": text, "version": version}})

    def ask(id, request, file, line, column, **options):
        return message("textDocument/" + request, {"textDocument": doc(file), "position": at(line, column), **options}, id)

    def session(stream, *args):
        proc = subprocess.run([SERVER, *args], input=b"".join(stream), capture_output=True, check=True)
        responses = list(replies(BytesIO(proc.stdout)))
        assert not any(m.get("params", {}).get("diagnostics") for m in responses), responses
        return {m["id"]: m["result"] for m in responses if "id" in m}

    def both_modes(stream):
        yield session(stream)
        yield session(stream, "--project", project)

    reader = (project / "reader.vive").read_text()
    stream = [
        message("initialize", {"capabilities": {}}, 1), message("initialized", {}),
        open_file("client"), open_file("policy"),
        ask(2, "definition", "client", 1, 7),
        ask(3, "definition", "policy", 1, 12),
        open_file("interface"), ask(10, "definition", "interface", 0, 3),
        ask(4, "signatureHelp", "policy", 1, 22),
        ask(5, "hover", "policy", 2, 25),
        message("vive/checkBodyEdit", {
            "textDocument": {**doc("policy"), "version": 1}, "entry": "valid", "text": "  return false",
        }, 6),
        message("vive/inspect", {
            "textDocument": {**doc("client"), "version": 1}, "entry": "accept", "position": at(1, 2),
            "trials": ["call valid input index answer ?", "call valid input missing answer ?"],
        }, 9),
        open_file("reader", reader.replace("input index u32le", "input missing u32le")),
        message("textDocument/didClose", {"textDocument": doc("reader")}),
        ask(7, "definition", "policy", 1, 12),
        message("shutdown", id=8), message("exit"),
    ]
    proc = subprocess.run([SERVER, "--project", project], input=b"".join(stream), capture_output=True)
    assert proc.returncode == 0, proc.stderr
    messages = list(replies(BytesIO(proc.stdout)))
    assert not [m for m in messages if "error" in m], messages
    values = {m["id"]: m["result"] for m in messages if "id" in m}
    assert values[2]["uri"] == doc("policy")["uri"] and values[2]["range"]["start"] == at(0, 11), values[2]
    assert values[3]["uri"] == doc("reader")["uri"] and values[3]["range"]["start"] == at(0, 11), values[3]
    assert values[10] == values[3], values[10]
    assert "value: word" in values[4]["signatures"][0]["label"] and values[4]["activeParameter"] == 1, values[4]
    assert "word" in values[5]["contents"]["value"] and "mixed_" not in values[5]["contents"]["value"], values[5]
    assert values[6]["documentChanges"][0]["edits"][0]["newText"] == "  return false"
    admitted, rejected = values[9]["trials"]
    assert admitted["admitted"] and admitted["calls"][0]["bindings"][1]["actual"] == "index", admitted
    assert not rejected["admitted"] and "missing" in rejected["reason"], rejected
    assert values[7] == values[3], values[7]
    reports = [m["params"] for m in messages if m.get("method") == "textDocument/publishDiagnostics"]
    errors = [r for r in reports if r["diagnostics"]]
    assert all(r["uri"] == doc("reader")["uri"] for r in errors), errors
    assert "missing" in errors[0]["diagnostics"][0]["message"], errors
    assert not [r for r in reports if r["uri"] == doc("reader")["uri"]][-1]["diagnostics"], reports
    assert (project / "reader.vive").read_text() == reader

    # The manifest keeps the alias, while opened buffers and definition
    # locations use the canonical path. Retarget it between requests.
    alias = project / "policy.vive"
    first = alias.rename(project / "first.vive")
    second = project / "second.vive"
    shutil.copyfile(first, second)
    alias.symlink_to(first)
    with subprocess.Popen([SERVER, "--project", project], stdin=subprocess.PIPE, stdout=subprocess.PIPE) as server:
        responses = replies(server.stdout)

        def response(request, id):
            server.stdin.write(request)
            server.stdin.flush()
            return next(reply["result"] for reply in responses if reply.get("id") == id)

        try:
            server.stdin.write(message("initialize", {"capabilities": {}}, 1) + message("initialized", {}) + open_file("client"))
            before = response(ask(2, "definition", "client", 1, 7), 2)
            assert before["uri"] == first.as_uri(), before
            alias.unlink()
            alias.symlink_to(second)
            server.stdin.write(message("workspace/didChangeWatchedFiles", {"changes": [{"uri": alias.as_uri(), "type": 2}]}))
            after = response(ask(3, "definition", "client", 1, 7), 3)
            assert after["uri"] == second.as_uri(), after

            server.stdin.write(open_file("policy", "\n" + second.read_text()))
            target = response(ask(4, "definition", "policy", 2, 17), 4)
            assert target == {"uri": second.as_uri(), "range": {"start": at(1, 17), "end": at(1, 20)}}, target
            value = response(ask(5, "hover", "policy", 2, 17), 5)
            assert value["contents"]["value"] == "src: bytes", value
            call = response(ask(6, "definition", "policy", 2, 12), 6)
            assert call == values[3], call
        finally:
            server.stdin.write(message("shutdown", id=7) + message("exit"))
            server.stdin.close()
            list(responses)
        assert server.wait() == 0

    # The raw Surface filename also names the Core reader once the
    # package identity is prepended. Their errors belong to distinct
    # open buffers, including when the manifest uses a symlink.
    core = "reader:7: α"
    (project / "reader.vive").rename(project / (core + ".vive"))
    logical = "packets@1/" + core + ".vive"
    (project / logical).parent.mkdir()
    alias.rename(project / logical)
    manifest = project / "vive.toml"
    manifest.write_text(manifest.read_text().replace("reader.vive", core + ".vive").replace("policy.vive", logical))
    invalid = "\n" * 7 + second.read_text().replace("read(src", "read(unknown")
    stream = [
        message("initialize", {"capabilities": {}}, 1), message("initialized", {}),
        open_file("second", invalid, 18),
        message("textDocument/didClose", {"textDocument": doc("second")}),
        open_file(core, reader.replace("input index u32le", "input missing u32le"), 19),
        message("shutdown", id=2), message("exit"),
    ]
    proc = subprocess.run([SERVER, "--project", project], input=b"".join(stream), capture_output=True)
    assert proc.returncode == 0, proc.stderr
    reports = [m["params"] for m in replies(BytesIO(proc.stdout)) if m.get("params", {}).get("diagnostics")]
    assert len(reports) == 2, reports
    user, physical = reports
    assert user["uri"] == second.as_uri() and user["version"] == 18, user
    issue = user["diagnostics"][0]
    assert issue["range"] == {"start": at(8, 17), "end": at(8, 24)}, issue
    assert "unknown place 'unknown'" in issue["message"], issue
    assert physical["uri"] == doc(core)["uri"] and physical["version"] == 19, physical
    assert "missing" in physical["diagnostics"][0]["message"], physical

    # Module qualifiers and their members follow the same source aliases
    # in a package and when the importer is checked on its own.
    modules = ["arithmetic", "middle"]
    for name in modules:
        shutil.copy(HERE / f"{name}.vive", project)
    manifest.write_text('[package]\nlanguage = "1"\nname = "aliases"\nversion = "1"\n' + "".join(
        f'[[module]]\nname = "{name}"\nsources = ["{name}.vive"]\n' for name in modules))
    with (project / "middle.vive").open("a") as src:
        src.write("pub fn a(x:bool):bool => x\npub fn use_a(x:bool):bool => a(x)\n")
    stream = [
        message("initialize", {"capabilities": {}}, 1), open_file("arithmetic"), open_file("middle"),
        ask(2, "references", "arithmetic", 0, 7, context={"includeDeclaration": False}),
        ask(3, "definition", "middle", 3, 11),
        ask(4, "definition", "middle", 5, 29),
        message("shutdown", id=5), message("exit"),
    ]
    for values in both_modes(stream):
        assert [r["range"]["start"] for r in values[2]] == [at(1, 7), at(1, 21), at(2, 19), at(2, 27), at(3, 9)]
        assert values[3]["uri"] == doc("arithmetic")["uri"] and values[3]["range"]["start"] == at(2, 7)
        assert values[4]["uri"] == doc("middle")["uri"] and values[4]["range"]["start"] == at(4, 7)

    # One alias names a type, a code family, a member and a local array.
    (project / "arithmetic.vive").write_text("module arithmetic\npub type K = u16\npub codes K = A B Key\npub fn len():word => 7\npub table Quantity u16\n  11\n")
    (project / "middle.vive").write_text("""module middle
import arithmetic (K as Key), arithmetic as t
pub fn caller() -> n:word
  Key:u8[2] := [1,2]
  n = sizeof<Key[Key::*.len]>() +% Key.len
  if 2 in Key::[A,Key]
    n +%= Key::Key
record Row K:u8[2] derive copy forget
pub fn sizes() -> n:word
  t := Row([7,9])
  n = sizeof<t.K[t.K::*.len]>() +% t.K.len +% (
    t).K.len
  n +%= t.len() +% sizeof<u8[t::*.len]>() +% t::max
codes t = First=u8.max max=3
codes Book columns cost:u8
  cost 9
pub fn charge():word
  cost := 1
  return cost +% Book::cost[0] +% Book::cost.cost +% t.Quantity[0]
static for k in [1]
  pub table Prices
    columns cost{k}:u16
    7
  pub fn read{k}(Prices:word):word => Prices::cost{k}[Prices]
  codes Flags{k} columns mask:u8
    Hit{k} 9
  pub fn flags{k}(Hit{k}:Bits):word => Flags{k}::Hit{k}.mask +% Hit{k}.mask +% Flags{k}::Hit{k}.`mask`
record Bits mask:word derive copy forget
""")
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("arithmetic"), open_file("middle"),
        ask(2, "definition", "middle", 4, 13),
        ask(3, "definition", "middle", 4, 36),
        ask(4, "references", "arithmetic", 2, 10, context={"includeDeclaration": False}),
        ask(5, "references", "arithmetic", 2, 18, context={"includeDeclaration": False}),
        ask(6, "references", "middle", 7, 11, context={"includeDeclaration": False}),
        ask(7, "references", "arithmetic", 3, 7, context={"includeDeclaration": False}),
        ask(8, "definition", "middle", 12, 29), ask(9, "definition", "middle", 12, 8),
        ask(10, "definition", "middle", 12, 48),
        ask(11, "references", "middle", 17, 3, context={"includeDeclaration": False}),
        ask(12, "references", "middle", 15, 3, context={"includeDeclaration": False}),
        ask(13, "references", "middle", 23, 17, context={"includeDeclaration": False}),
        ask(14, "references", "middle", 14, 19, context={"includeDeclaration": False}),
        ask(15, "definition", "middle", 23, 38), ask(16, "definition", "middle", 23, 46),
        ask(17, "definition", "middle", 18, 55),
        ask(18, "references", "middle", 27, 12, context={"includeDeclaration": False}),
        ask(19, "references", "middle", 24, 25, context={"includeDeclaration": False}),
        message("shutdown", id=20), message("exit"),
    ]):
        assert values[2]["uri"] == doc("arithmetic")["uri"] and values[2]["range"]["start"] == at(1, 9)
        assert values[3]["uri"] == doc("middle")["uri"] and values[3]["range"]["start"] == at(3, 2)
        assert [r["range"]["start"] for r in values[4]] == [at(4, 17), at(5, 10), at(6, 10), at(10, 17)]
        assert [r["range"]["start"] for r in values[5]] == [at(5, 18), at(6, 15)]
        assert [r["range"]["start"] for r in values[6]] == [at(10, 35), at(11, 6)]
        assert [r["range"]["start"] for r in values[7]] == [at(12, 8)]
        assert values[8]["range"]["start"] == at(13, 6)
        assert values[9]["uri"] == doc("arithmetic")["uri"] and values[9]["range"]["start"] == at(0, 7)
        assert values[10]["range"]["start"] == at(13, 23)
        assert [r["range"]["start"] for r in values[11]] == [at(18, 9)]
        assert [r["range"]["start"] for r in values[12]] == [at(18, 40)]
        assert [r["range"]["start"] for r in values[13]] == [at(23, 54)]
        assert [r["range"]["start"] for r in values[14]] == [at(18, 23), at(18, 45)]
        assert values[15]["range"]["start"] == at(20, 12)
        assert values[16]["range"]["start"] == at(21, 12)
        assert values[17]["uri"] == doc("arithmetic")["uri"] and values[17]["range"]["start"] == at(4, 10)
        assert [r["range"]["start"] for r in values[18]] == [at(26, 64)]
        assert [r["range"]["start"] for r in values[19]] == [at(26, 96)]

    # Labels name the provider's places even when a destination repeats
    # the label or an earlier type annotation.
    exits = "pub fn read(x:word) -> value:word ! word:word"
    call = "  if try invoke a.read(x:x, value:value, word:word)"
    member = "  pub fn Box_n{k}(box:Box,pad:word=1,fee:word=2):word => box.n +% fee"
    shared = "  fn amount{k}(box:a.Box):word => box.n{k}(fee:3)"
    second = "fn two(box:a.Box):word => box.n2(fee:2)"
    step = "pub fn step(edit x:word, delta:word):word"
    first = "  before := rows[1].x[0].inc(delta:1)"
    last = "  return rows[0].x[1].inc(delta:3)"
    (project / "arithmetic.vive").write_text(f"module arithmetic\n{exits}\n  if x == 0 fail 9\n  return x\n"
                                             f"pub record Box n:word derive copy forget\nstatic for k in [1 2]\n{member}\n"
                                             f"{step}\n  x +%= delta\n  return x\n")
    (project / "middle.vive").write_text("module middle\nimport arithmetic as a\npub fn use(x:word):word\n"
                                         f"{call}\n    return value\n  return word\nstatic for k in [1 2]\n{shared}\n{second}\n"
                                         "methods a.step as inc\nrecord Cells repr C x:word[2] derive copy forget\n"
                                         f"fn twice(edit rows:Cells[2]):word\n{first}\n{last}\n"
                                         f"static for k in [1 2]\n  fn tick{{k}}(edit rows:Cells[2]):word\n  {last}\n")
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("arithmetic"), open_file("middle"),
        ask(2, "definition", "middle", 3, call.index("x:")),
        ask(3, "definition", "middle", 3, call.index("word:")),
        ask(4, "definition", "middle", 5, len("  return ")),
        ask(5, "references", "arithmetic", 1, exits.index("value"), context={"includeDeclaration": False}),
        ask(6, "references", "middle", 4, len("    return "), context={"includeDeclaration": False}),
        ask(7, "signatureHelp", "middle", 7, shared.index("3")),
        ask(8, "references", "middle", 8, second.index("n2"), context={"includeDeclaration": True}),
        ask(9, "references", "middle", 13, last.index("inc"), context={"includeDeclaration": True}),
        ask(10, "definition", "middle", 16, 2 + last.index("delta")),
        ask(11, "signatureHelp", "middle", 16, 2 + last.index("3")),
        message("shutdown", id=12), message("exit"),
    ]):
        for n, file, start in [(2, "arithmetic", at(1, exits.index("x:"))), (3, "arithmetic", at(1, exits.index("word:"))),
                               (4, "middle", at(3, call.rindex("word")))]:
            assert values[n]["uri"] == doc(file)["uri"] and values[n]["range"]["start"] == start, values[n]
        assert [r["range"]["start"] for r in values[5]] == [at(3, call.index("value"))], values[5]
        assert [r["range"]["start"] for r in values[6]] == [at(4, len("    return "))], values[6]
        assert values[7]["activeParameter"] == 2
        assert values[8] == [location("arithmetic", 6, member, "Box_n{k}"),
                             location("middle", 7, shared, "n{k}"), location("middle", 8, second, "n2")]
        assert location("arithmetic", 7, step, "step") in values[9]
        for row, text in ((12, first), (13, last), (16, "  " + last)):
            assert location("middle", row, text, "inc") in values[9]
        assert values[10] == location("arithmetic", 7, step, "delta")
        assert values[11]["activeParameter"] == 1

    page = "  pub signature Page{k}(n:word)"
    helper = "fn inspect(..Page2):word => n"
    pair = "fn sum(..a.Left, ..tail:a.Right):word => n +% tail.n"
    inputs = "  pub signature Inputs{k}(value{k}:word)"
    worker = "  fn read{k}(..Inputs{k},pad:word=1,extra{k}:word=2):word => value{k} +% extra{k}"
    relay = "  fn relay{k}<T:integer>(seed:T):word => read{k}(value{k}:word(seed),extra{k}:0)"
    pick = "fn pick():word => read2(value2:1,extra2:2) +% relay1<word>(seed:1) +% relay2<word>(seed:2)"
    (project / "pages.vive").write_text(f"module pages\nstatic for k in [1 2]\n{page}\n{helper}\n"
                                       f"static for k in [1 2]\n{inputs}\n{worker}\n{relay}\n{pick}\n")
    (project / "arithmetic.vive").write_text("module arithmetic\ntype Cell = bytes<u16be>\n"
                                             "pub signature Read(src.Cell:bytes)\npub signature Use(..Read) -> n:word\n"
                                             "pub import pages (Page1 as Left, Page2 as Right, Inputs2 as Source2)\n"
                                             "pub family Supply\n  signature Bonus(count:word)\n")
    late = "  fn inc(..Gain, ..`Extra`):word => step +% count"
    load = "  fn load{k}(..a.Source{k}):word => value{k}"
    (project / "middle.vive").write_text("""import arithmetic as a
type Cell = bytes<u16le>
pub fn read(..a.Read):word
  place chosen = Cell
  sum := 0
  for place item in chosen
    sum +%= item
  return sum
signature: data.Cell:bytes
pub fn own(data):word => Cell[0]
pub fn marker [checked]:a.Use => Cell[0]
""" + pair + f"\nstatic for k in [2]\n{load}\nsignature Gain(step:word)\nfamily Late Extra\n{late}\n"
        "instantiate a.Supply\ninstantiate Late Bonus\n")
    stream = [
        message("initialize", {"capabilities": {}}, 1), open_file("middle"),
        ask(2, "definition", "middle", 3, 17),
        ask(3, "hover", "middle", 5, 20),
        ask(4, "references", "middle", 6, 12, context={"includeDeclaration": True}),
        ask(5, "definition", "middle", 9, 25),
        ask(6, "definition", "middle", 10, 33),
        ask(7, "definition", "middle", 2, 17),
        ask(8, "hover", "middle", 10, 27),
        open_file("pages"), ask(9, "references", "middle", 11, pair.index("Right"), context={"includeDeclaration": True}),
        ask(10, "definition", "pages", 6, worker.index("Inputs")),
        ask(11, "definition", "pages", 8, pick.index("value2")),
        ask(12, "definition", "pages", 8, pick.index("extra2")),
        ask(13, "definition", "middle", 13, load.index("Source")),
        ask(14, "references", "pages", 8, pick.index("value2"), context={"includeDeclaration": False}),
        ask(15, "references", "pages", 8, pick.rindex("seed"), context={"includeDeclaration": False}),
        ask(16, "definition", "pages", 7, relay.index("read")),
        ask(17, "references", "middle", 13, load.index("Source"), context={"includeDeclaration": True}),
        ask(19, "signatureHelp", "pages", 7, relay.index(":0") + 1),
        ask(20, "definition", "middle", 16, late.index("Gain")),
        ask(21, "definition", "middle", 16, late.index("Extra")),
        message("shutdown", id=18), message("exit"),
    ]
    for values in both_modes(stream):
        assert values[2] == {**doc("middle"), "range": {"start": at(2, 14), "end": at(2, 20)}}
        assert "u16be" in values[3]["contents"]["value"]
        assert [r["range"]["start"] for r in values[4]] == [at(5, 12), at(6, 12)]
        assert values[5]["range"]["start"] == at(9, 11)
        assert values[6]["range"] == {"start": at(10, 24), "end": at(10, 29)}
        assert values[7] == {**doc("arithmetic"), "range": {"start": at(2, 14), "end": at(2, 18)}}
        assert "Use(..Read) -> n:word" in values[8]["contents"]["value"]
        refs = [location("pages", 2, page, "Page{k}"), location("pages", 3, helper, "Page2"),
                location("middle", 11, pair, "a.Right")]
        assert len(values[9]) == len(refs) and all(r in values[9] for r in refs), values[9]
        assert values[10] == location("pages", 5, inputs, "Inputs{k}")
        assert values[11] == location("pages", 6, worker, "Inputs{k}")
        assert values[12] == location("pages", 6, worker, "extra{k}")
        assert values[13] == values[10]
        assert values[14] == [location("pages", 6, worker, "value{k}"), location("pages", 7, relay, "value{k}"),
                              location("pages", 8, pick, "value2")], values[14]
        assert [r["range"]["start"] for r in values[15]] == [at(7, relay.rindex("seed")), at(8, pick.rindex("seed"))]
        assert values[16] == location("pages", 6, worker, "read{k}")
        assert values[19]["activeParameter"] == 2
        assert values[19]["signatures"][0]["parameters"][2]["label"].startswith("extra")
        assert values[20] == location("middle", 14, "signature Gain", "Gain")
        assert values[21] == location("arithmetic", 6, "  signature Bonus", "Bonus")
        uses = [values[10], values[11], location("middle", 13, load, "a.Source{k}")]
        assert len(values[17]) == len(uses) and all(site in values[17] for site in uses), values[17]

    get = "pub fn get<T:integer>(..First, ..Second):T => x +% y"
    frame = "pub frame Pair left:word keep:owner"
    (project / "arithmetic.vive").write_text(
        f"module arithmetic\nsignature First<T>(x:T)\nsignature Second<T>(y:T)\n{get}\n{frame}\n  state part left\n  expose left\n")
    same = "  fn read{k}: Value => Value"
    call = "pub fn calculate(n:word):word => a.get(x:n, y:n) +% read1(Value:n, spare:0)"
    use = "pub proc use(a:Item, %a.Pair.part, out?:word) ok(a, %a.Pair.part, out) err(a, %a.Pair.part)"
    body = "  out = left +% a.Pair"
    (project / "middle.vive").write_text("module middle\nimport arithmetic as a\n"
        f"signature Own(Value:word, spare:word)\nsignature Value(..Own):word\nstatic for k in [1]\n{same}\n{call}\n"
        f"record Item Pair:word\n{use}\n{body}\n  return\n")
    stream = [
        message("initialize", {"capabilities": {}}, 1), open_file("arithmetic"), open_file("middle"),
        ask(2, "definition", "middle", 6, call.index("x:")),
        ask(3, "references", "middle", 6, call.index("y:"), context={"includeDeclaration": True}),
        ask(4, "definition", "middle", 5, same.index("Value")),
        ask(5, "definition", "middle", 6, call.index("Value")),
        ask(6, "completion", "middle", 5, same.rindex("Value")),
        ask(7, "definition", "middle", 8, use.index("Pair")),
        ask(8, "definition", "middle", 8, use.index("part")),
        ask(9, "definition", "middle", 9, body.index("left")),
        ask(10, "definition", "arithmetic", 5, 13),
        ask(11, "definition", "middle", 9, body.index("Pair")),
        ask(12, "hover", "middle", 8, use.index("Pair")),
        ask(13, "completion", "middle", 8, use.index("part")),
        message("shutdown", id=14), message("exit"),
    ]
    for values in both_modes(stream):
        assert values[2] == location("arithmetic", 3, get, "First")
        refs = [location("arithmetic", 3, get, label) for label in ("Second", "y")]
        refs.append(location("middle", 6, call, "y"))
        assert len(values[3]) == len(refs) and all(r in values[3] for r in refs)
        assert values[4]["range"]["start"] == at(3, 10)
        assert values[5] == location("middle", 5, same, "Value")
        labels = [v["label"] for v in values[6]]
        assert "spare" in labels and not any(name.startswith("#") for name in labels)
        assert values[7] == location("arithmetic", 4, frame, "Pair")
        assert values[8]["range"]["start"] == at(5, 8)
        assert values[9] == location("middle", 8, use, "a.Pair")
        assert values[10] == location("arithmetic", 4, frame, "left")
        assert values[11]["range"]["start"] == at(7, 12)
        assert values[12]["contents"]["value"] == "pub frame a.Pair left:word"
        assert [v["label"] for v in values[13]] == ["a.Pair.empty", "a.Pair.part"]

    # Resolve the same alias from a logical and a physical caller.
    (project / "arithmetic.vive").write_text("module arithmetic\npub fn increment(x:word) -> y:word => x +% 1\n")
    (project / "middle.vive").write_text("module middle\nimport arithmetic as a\n"
                                       "pub fn calculate(x:word) -> y:word\n  return a.increment(x)\n")

    def check_imports(sites):
        stream = [
            message("initialize", {"capabilities": {}}, 1), open_file("arithmetic"), open_file("middle"),
            ask(2, "references", "arithmetic", 0, 7, context={"includeDeclaration": False}),
            ask(3, "references", "arithmetic", 1, 7, context={"includeDeclaration": False}),
            message("shutdown", id=4), message("exit"),
        ]
        for values in both_modes(stream):
            assert [r["range"]["start"] for r in values[2]] == sites, values[2]
            assert [r["range"]["start"] for r in values[3]] == [sites[-1]], values[3]

    check_imports([at(1, 7), at(1, 21), at(3, 9)])
    (project / "middle.vive").write_text("""import arithmetic as a
proc a in x:word out?:word ok = out err =
  set out 5
  return ok
end
proc calculate in x:word out?:word ok = out err =
  call a.increment x out ?
  return ok
end
""")
    check_imports([at(0, 7), at(0, 21), at(6, 7)])

    (project / "arithmetic.vive").write_text("module arithmetic\npub fn add(a:word,b:word,c:word):word => a\n")
    both = "pub fn both():word => lane.add(6,2,8) +% lane.`add`(6,2,8)"
    (project / "middle.vive").write_text("module middle\nimport arithmetic as lane\n" + both + "\n")
    check_imports([at(1, 7), at(1, 21), at(2, both.rindex("lane"))])

    (project / "arithmetic.vive").write_text("module arithmetic\npub fn from_bits(n:word):word => n\n")
    for owner, params, use, place, worker in [
        ("T", "<T:float>", "<f32>", "x", "T.`from_bits`"),
        ("word", "", "", "word", "word.from_bits"),
    ]:
        call = f"  return {place}.bits +% {worker}(n)"
        (project / "middle.vive").write_text(f"module middle\nimport arithmetic as {owner}\n"
            f"fn cast{params}(n:word):word\n  {place} := {owner}.from_bits(n)\n{call}\n"
            f"pub fn calculate():word => cast{use}(2)\n")
        check_imports([at(1, 7), at(1, 21), at(4, call.index(worker))])

    call = "`my-lib`.`from_bits`"
    (project / "middle.vive").write_text(f"module middle\nimport arithmetic as `my-lib`\npub fn calculate():word => {call}(2)\n")
    for values in both_modes([message("initialize", {"capabilities": {}}, 1), open_file("middle"),
                              ask(2, "completion", "middle", 2, 0), message("shutdown", id=3), message("exit")]):
        worker = next(c for c in values[2] if c["label"] == "my-lib.from_bits")
        assert worker["textEdit"]["newText"] == call

    for selector, formal in [("max", ""), ("bits", "word:word")]:
        (project / "arithmetic.vive").write_text(f"module arithmetic\npub fn {selector}():word => 43\n")
        both = f"pub fn calculate({formal}):word => word.{selector} +% word.{selector}()"
        (project / "middle.vive").write_text("module middle\nimport arithmetic as word\n" + both + "\n")
        check_imports([at(1, 7), at(1, 21), at(2, both.rindex("word."))])

    # File-private helpers also take precedence after another file
    # publishes a procedure with the same spelling.
    (project / "vive.toml").write_text("""[package]
language = "1"
name = "helpers"
version = "1"

[[module]]
name = "helpers"
sources = ["alias.vive", "right.vive", "logical.vive"]
""")
    helper = """proc h in arg:word out?:word ok = out err =
  set out {value}
  return ok
end
pub proc {name} in h:word out?:word ok = out err =
  call h h out ?
  return ok
end
"""
    (project / "left.vive").write_text(helper.format(name="left", value=4))
    (project / "alias.vive").symlink_to("left.vive")
    right = helper.format(name="right", value=13)
    (project / "right.vive").write_text(right)
    logical = "module helpers\nfn h(x:bool):bool => x\npub fn logical(x:bool):bool => h(x)\n"
    (project / "logical.vive").write_text(logical)
    stream = [
        message("initialize", {"capabilities": {}}, 1), message("initialized", {}),
        open_file("left"), open_file("right"), open_file("logical"),
        ask(2, "definition", "left", 5, 7),
        ask(3, "definition", "right", 5, 7),
        ask(4, "definition", "logical", 2, logical.splitlines()[2].index("h(")),
        message("textDocument/didChange", {
            "textDocument": {**doc("right"), "version": 2},
            "contentChanges": [{"text": "pub " + right}],
        }),
        ask(5, "definition", "left", 5, 7),
        ask(6, "definition", "right", 5, 7),
        ask(7, "definition", "left", 5, 9),
        message("shutdown", id=8), message("exit"),
    ]
    proc = subprocess.run([SERVER, "--project", project], input=b"".join(stream), capture_output=True)
    assert proc.returncode == 0, proc.stderr
    values = {m["id"]: m["result"] for m in replies(BytesIO(proc.stdout)) if "id" in m}
    for id, name, line, column in [(2, "left", 0, 5), (3, "right", 0, 5), (4, "logical", 1, 3),
                                   (5, "left", 0, 5), (6, "right", 0, 9), (7, "left", 4, 17)]:
        expected_range = {"start": at(line, column), "end": at(line, column + 1)}
        assert values[id] == {"uri": doc(name)["uri"], "range": expected_range}, values[id]

    # Definition links use the name after a UTF-16 comment.
    manifest.write_text('[package]\nlanguage="1"\nname="headers"\nversion="1"\n[[module]]\nname="headers"\nsources=["headers.vive"]\n')
    headers = """module headers
pub fn /*😀*/ adjust(x:word):word => x +% 1
pub fn score(x:word):word => adjust(x)
"""
    (project / "headers.vive").write_text(headers)
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("headers"),
        ask(2, "definition", "headers", 2, headers.splitlines()[2].index("adjust")),
        message("shutdown", id=3), message("exit"),
    ]):
        assert values[2] == {**doc("headers"), "range": {"start": at(1, 14), "end": at(1, 20)}}, values[2]

    # The two outcomes and the parameter use the same spelling. A call
    # label still points to the callee when the argument shadows it.
    manifest.write_text('[package]\nlanguage="1"\nname="scopes"\nversion="1"\nsources=["scopes.vive"]\n')
    scoped = """fn next(value:word):word => value + 1
fn read(n:word) -> good:word ! code:bool
  if n == 0 fail false
  return n
pub fn choose(value:word):word
  match try read(value)
    ok(value) =>
      branch := next(value:value)
      return branch
    err(value) =>
      if value
        return 3
  return value
namespace count
  pub fn offset(n:word):word
    if n > 0
      n := n +% 1
      return n
    return n

pub record Row<T> item:T derive copy forget
fn shadow<T:integer>(x:T):T
  before := T.max
  T := Row<T>(x)
  return T.item
fn id<T:integer>(T:T):T => T
fn mixed(x:word):word = core(out)
set out x
return ok
end
signature Step(value:word) -> total:word
fn step(seed:word):word
  if seed > 0
    next := fn:Step
      bump := fn(y:word):Score => Score(next(y) +% seed)
      answer := bump(value).points
      total = answer
    applyStep := fn():word => next(value:3)
    return applyStep()
  return next(0)
record Score points:word derive copy forget
"""
    (project / "scopes.vive").write_text(scoped)
    rows = scoped.splitlines()
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("scopes"),
        ask(2, "definition", "scopes", 7, rows[7].index("value")),
        ask(3, "definition", "scopes", 7, rows[7].rindex("value")),
        ask(4, "definition", "scopes", 8, rows[8].index("branch")),
        ask(5, "hover", "scopes", 10, rows[10].index("value")),
        ask(6, "definition", "scopes", 12, rows[12].index("value")),
        ask(7, "definition", "scopes", 16, rows[16].rindex("n")),
        ask(8, "definition", "scopes", 17, rows[17].rindex("n")),
        ask(9, "definition", "scopes", 22, rows[22].index("T")),
        ask(10, "definition", "scopes", 23, rows[23].rindex("T")),
        ask(11, "definition", "scopes", 24, rows[24].index("T")),
        ask(12, "references", "scopes", 25, rows[25].rindex("T"), context={"includeDeclaration": True}),
        ask(13, "definition", "scopes", 27, rows[27].index("x")),
        ask(14, "definition", "scopes", 34, rows[34].index("next")),
        ask(15, "definition", "scopes", 35, rows[35].index("bump")),
        ask(16, "definition", "scopes", 36, rows[36].index("total")),
        ask(17, "definition", "scopes", 37, rows[37].index("value")),
        ask(18, "references", "scopes", 37, rows[37].index("next"), context={"includeDeclaration": True}),
        ask(19, "signatureHelp", "scopes", 37, rows[37].index("3")),
        ask(20, "definition", "scopes", 39, rows[39].index("next")),
        ask(21, "definition", "scopes", 33, rows[33].index("Step")),
        ask(22, "references", "scopes", 37, rows[37].index("value"), context={"includeDeclaration": True}),
        ask(23, "definition", "scopes", 36, rows[36].index("answer")),
        ask(24, "definition", "scopes", 35, rows[35].index("points")),
        message("shutdown", id=25), message("exit"),
    ]):
        for id, line, name in [(2, 0, "value"), (3, 6, "value"), (4, 7, "branch"), (6, 4, "value"), (13, 26, "x:word")]:
            assert values[id]["range"]["start"] == at(line, rows[line].index(name)), values[id]
        assert values[5]["contents"]["value"] == "value: bool", values[5]
        assert [r["range"]["start"] for r in values[12]] == [at(25, rows[25].index("T:T")), at(25, rows[25].rindex("T"))]
        # Initializers read the enclosing scope before the new name is bound.
        for id, line, spelling in [(7, 14, "n:word"), (8, 16, "n :="),
                                   (9, 21, "T:integer"), (10, 21, "T:integer"), (11, 23, "T :=")]:
            assert values[id]["range"]["start"] == at(line, rows[line].index(spelling)), values[id]
        # Captures are hidden from callers. The local worker shadows next only within the branch.
        for id, line, name in [(14, 0, "next"), (15, 34, "bump"), (16, 33, "Step"),
                               (17, 33, "Step"), (20, 0, "next"), (21, 30, "Step"),
                               (23, 35, "answer"), (24, 40, "points")]:
            assert values[id]["range"]["start"] == at(line, rows[line].index(name)), values[id]
        assert sorted(r["range"]["start"]["line"] for r in values[18]) == [33, 37]
        signature = values[19]["signatures"][0]["label"]
        assert "value" in signature and "seed" not in signature, signature
        assert sorted(r["range"]["start"]["line"] for r in values[22]) == [33, 35, 37]

    # Only declarations in this namespace can offer short names.
    manifest.write_text('[package]\nlanguage = "1"\nname = "names"\nversion = "1"\nsources = ["names.vive"]\n')
    names = """fn outer(x:word) -> y:word => x
namespace alpha
  fn value(value:word) -> y:word => value
  fn one(value:word) -> y:word => value(value)

fn two(x:word) -> y:word => alpha_value(x)
fn three(x:word) -> y:word => outer(x)
namespace numbers
  static for i in [1, 2]
    fn pick{i}(x:word) -> y:word => x
  fn probe(x:word) -> y:word => pick1(pick2(x))
methods word_read as read
fn last(x:word) -> y:word => numbers_pick2(alpha_one(x))
codes Tags
  namespace alpha

fn plain(x:word) -> y:word => outer(x)
fn word_read(x:word) -> y:word => x
fn observe(x:word) -> y:word => x.read()
namespace alpha
  fn again(x:word):word => value(outer(x))
places value:word
namespace alpha
  fn direct(value:word) -> y:word
    if !try invoke one value:value y:y then invoke value value:value y:y ?
  fn word<T:integer>(x:T):T => x +% 1
  fn combine(x:word):word => word(x) +% word<word>(x) +% alpha_word(x)
record Item x:word derive copy forget
record Holder item:Item derive copy forget
fn item(x:word):word => x
fn convert(Item:Item):word => item(Item.x)
type Payload = Item
fn min(a:word,b:word):word => a +% b
fn mixed(x:word):word => min(x, 5) +% `min`(x, 5)
fn sizeof<T>():word => 43
fn query():word => sizeof<word>() +% `sizeof`<word>()
record Box<T> T:T derive copy forget
type Items<T> = Box<T>
static for j in [1, 2]
  record Slot{j}<T> value:T derive copy forget
fn pair(a:Slot1<word>,b:Slot2<word>):word => a.value +% b.value
fn fetch(x:word):word => x
namespace red
  fn lookup(x:word):word => x
namespace blue
  fn lookup(x:word):word => x
family Select Space Name Target
  namespace Space
    fn Name(n:word):word => fetch(x:n) +% `Target`(x:n)
instantiate Select red pick lookup
instantiate Select blue pick lookup
family Fixed
  namespace blue
    fn direct(n:word) -> y:word
      permit[] invoke fetch(n,y)?
instantiate Fixed
fn alpha_outer(x:word):word => 99
"""
    (project / "names.vive").write_text(names)
    col = names.splitlines()[3].index("value(")
    first = names.splitlines()[10].index("pick1")
    stream = [
        message("initialize", {"capabilities": {}}, 1), open_file("names"),
        ask(2, "definition", "names", 3, col),
        ask(3, "references", "names", 2, 5, context={"includeDeclaration": False}),
        ask(4, "signatureHelp", "names", 3, col + len("value(")),
        ask(5, "documentSymbol", "names", 0, 0),
        ask(6, "definition", "names", 10, first),
        ask(7, "references", "names", 10, first, context={"includeDeclaration": False}),
        ask(8, "definition", "names", 12, names.splitlines()[12].index("numbers_pick2")),
        ask(9, "definition", "names", 12, names.splitlines()[12].index("alpha_one(")),
        ask(10, "references", "names", 2, 11, context={"includeDeclaration": False}),
        ask(11, "definition", "names", 3, col + len("value(")),
        ask(12, "definition", "names", 16, names.splitlines()[16].index("outer(")),
        ask(39, "definition", "names", 20, names.splitlines()[20].index("outer(")),
        ask(14, "definition", "names", 18, names.splitlines()[18].index("read(")),
        ask(15, "references", "names", 25, 5, context={"includeDeclaration": False}),
        ask(16, "references", "names", 27, 7, context={"includeDeclaration": False}),
        ask(17, "definition", "names", 30, names.splitlines()[30].index("item(")),
        ask(18, "references", "names", 32, 3, context={"includeDeclaration": False}),
        ask(19, "signatureHelp", "names", 33, names.splitlines()[33].index("min(") + 4),
        ask(20, "completion", "names", 33, names.splitlines()[33].index("min(") + 3),
        ask(21, "completion", "names", 26, names.splitlines()[26].index("word(x)") + 4),
        ask(22, "references", "names", 34, 3, context={"includeDeclaration": False}),
        *(ask(n, "references", "names", n, names.splitlines()[n].index("T"),
              context={"includeDeclaration": False}) for n in (36, 37)),
        ask(38, "references", "names", 40, 10, context={"includeDeclaration": True}),
        *(ask(i, "references", "names", row, col, context={"includeDeclaration": False})
          for i, row, col in [(41, 41, 3), (42, 43, 5), (43, 45, 5)]),
        ask(46, "definition", "names", 48, 7),
        ask(47, "references", "names", 45, 12, context={"includeDeclaration": False}),
        message("shutdown", id=13), message("exit"),
    ]
    for values in both_modes(stream):
        declared = {"start": at(2, 5), "end": at(2, 10)}
        assert values[2] == {**doc("names"), "range": declared}, values[2]
        assert [r["range"]["start"] for r in values[3]] == [
            at(3, col), at(5, names.splitlines()[5].index("alpha_value")),
            at(20, names.splitlines()[20].index("value(")),
            at(24, names.splitlines()[24].index("value value:"))], values[3]
        assert "alpha_value" in values[4]["signatures"][0]["label"], values[4]
        outline = {s["name"]: s for s in values[5]}
        assert outline["alpha_value"]["selectionRange"] == declared
        assert outline["numbers_pick1"]["range"] == outline["numbers_pick2"]["range"]
        assert values[6]["range"] == {"start": at(9, 7), "end": at(9, 14)}, values[6]
        assert [r["range"]["start"] for r in values[7]] == [at(10, first)], values[7]
        assert values[8] == values[6], values[8]
        assert values[9]["range"]["start"] == at(3, 5), values[9]
        assert [r["range"]["start"] for r in values[10]] == [
            at(2, names.splitlines()[2].rindex("value")), at(24, names.splitlines()[24].rindex("value:value"))]
        assert values[11]["range"]["start"] == at(3, names.splitlines()[3].index("value:"))
        assert values[12]["range"]["start"] == at(0, 3), values[12]
        assert values[39] == values[12], values[39]
        assert values[14]["range"]["start"] == at(17, 3), values[14]
        calls = names.splitlines()[26]
        assert [r["range"]["start"] for r in values[15]] == [
            at(26, calls.index("word<")), at(26, calls.index("alpha_word"))], values[15]
        assert [r["range"]["start"] for r in values[16]] == [
            at(28, 19), at(30, 16), at(31, 15)], values[16]
        assert values[17]["range"]["start"] == at(29, 3), values[17]
        assert [s["selectionRange"]["start"] for s in values[5] if s["name"] in ("Item", "item")] == [
            at(27, 7), at(29, 3)]
        assert [r["range"]["start"] for r in values[18]] == [at(33, names.splitlines()[33].index("`min`"))]
        assert values[19] is None
        assert [r["range"]["start"] for r in values[22]] == [at(35, names.splitlines()[35].index("`sizeof`"))]
        for n in (36, 37):
            assert [r["range"]["start"] for r in values[n]] == [at(n, names.splitlines()[n].rindex("T"))]
        assert [r["range"] for r in values[38]] == [
            {"start": at(39, 9), "end": at(39, 16)}, {"start": at(40, 10), "end": at(40, 15)}]
        assert [r["range"]["start"] for r in values[41]] == [
            at(n, names.splitlines()[n].index("fetch")) for n in (48, 54)]
        assert values[46]["range"]["start"] == at(48, 7)
        assert values[42] == values[43] and [r["range"]["start"] for r in values[42]] == [
            at(48, names.splitlines()[48].index("`Target`"))]
        assert [r["range"]["start"] for r in values[47]] == [
            at(45, names.splitlines()[45].rindex("x")), at(48, names.splitlines()[48].rindex("x:n"))]
        for i, name, spelling in [(20, "min", "`min`"), (21, "word", "alpha_word")]:
            edit = next(c["textEdit"] for c in values[i] if c["label"] == name)
            assert edit["newText"] == spelling, edit

    # The selection names the provider even when the caller has its own api_sum.
    header = "  pub fn sum(a:word=1, `else`:word=2):word => if a == 0 then `else` else a +% else"
    call = "fn run():word => sum(`else`: n.api_sum())"
    (project / "named.vive").write_text(f"namespace api\n{header}\n")
    (project / "names.vive").write_text(
        f"import named as n (\n  api_sum as sum)\nfn api_sum():word => 0\n{call}\n")
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("named"), open_file("names"),
        ask(2, "definition", "names", 1, 2),
        ask(3, "references", "names", 3, call.index("sum"), context={"includeDeclaration": False}),
        ask(4, "definition", "names", 3, call.index("`else`")),
        ask(5, "signatureHelp", "names", 3, call.index("n.")),
        ask(6, "references", "named", 1, header.rindex("`else`"), context={"includeDeclaration": False}),
        message("shutdown", id=7), message("exit"),
    ]):
        assert values[2]["uri"] == values[4]["uri"] == doc("named")["uri"]
        assert values[2]["range"]["start"] == at(1, header.index("sum"))
        assert values[4]["range"]["start"] == at(1, header.index("`else`"))
        assert values[5]["activeParameter"] == 1
        assert [r["range"]["start"] for r in values[3]] == [
            at(1, 2), at(1, 13), at(3, call.index("sum")), at(3, call.index("n."))]
        refs = sorted(values[6], key=lambda r: r["uri"])
        assert [(r["uri"], r["range"]["start"]) for r in refs] == [
            (doc("named")["uri"], at(1, header.rindex("`else`"))),
            (doc("named")["uri"], at(1, header.rindex("else"))),
            (doc("names")["uri"], at(3, call.index("`else`")))]

    # Both imported receiver methods project different records at the same site.
    provider = """pub record Left n:word derive copy forget
pub record Right n:word derive copy forget
pub record First out out1:word derive copy forget
pub record Second out out2:word derive copy forget
pub fn Left_read(self:&Left, step:word):First => First(step, step)
pub fn Right_read(self:&Right, step:word):Second => Second(step, step)
"""
    call = "    return (xs[1].read(2)).out +% xs[0].{pick}(3).out{k}"
    (project / "named.vive").write_text(provider)
    (project / "names.vive").write_text(
        "import named as n\nrecord Decoy out:word derive copy forget\n"
        "fn `return`(x:word):Decoy => Decoy(x)\n"
        "static for T k pick in [n.Left 1 read, n.Right 2 read]\n  fn use{k}():word\n"
        "    xs:T[2] := ..0\n" + call + "\n")
    fields = [location("named", n, provider.splitlines()[n], "out") for n in (2, 3)]
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("names"), open_file("named"),
        ask(2, "definition", "names", 6, call.index("out")),
        *(ask(n + 1, "references", "named", n, provider.splitlines()[n].index("out"),
              context={"includeDeclaration": False}) for n in (2, 3)),
        *(ask(n + 3, "references", "named", n, provider.splitlines()[n].rindex("out"),
              context={"includeDeclaration": False}) for n in (2, 3)),
        message("shutdown", id=7), message("exit"),
    ]):
        assert values[2] in fields, values[2]
        assert values[3] == values[4] == [location("names", 6, call, ".out")], values
        assert values[5] == values[6] == [location("names", 6, call, ".out{k}")], values

    # Two private instances share a family header. The provider has its own go1.
    manifest.write_text('[package]\nlanguage="1"\nname="issuers"\nversion="1"\n'
                        'sources=["provider.vive","east.vive","west.vive"]\n')
    local = "fn go1(z:word):word => z"
    original = "pub fn original():word => go1(z:3)"
    template = "  fn go{k}(..s:Step{k}):word"
    capture = "    act := fn(pad:word=1,v{V}:word=2):word => s.{V} +% v{V}"
    result = "    return act(v{V}:3)"
    (project / "provider.vive").write_text(f"{local}\n{original}\npub family Make k V\n"
                                           "  signature Step{k}({V}:word)\n"
                                           f"{template}\n{capture}\n{result}\n")
    calls = {}
    for file, role in [("east", "alpha"), ("west", "beta")]:
        calls[file] = f"pub fn {file}():word => go1(s.{role}:2)"
        (project / (file + ".vive")).write_text(f'import "provider.vive" (Make)\n'
                                                f'instantiate Make 1 {role}\n{calls[file]}\n')
    values = session([
        message("initialize", {"capabilities": {}}, 1),
        open_file("provider"), open_file("east"), open_file("west"),
        ask(2, "definition", "provider", 1, original.index("go1")),
        ask(3, "definition", "west", 2, calls["west"].index("beta")),
        ask(4, "references", "east", 2, calls["east"].index("go1"), context={"includeDeclaration": True}),
        ask(5, "definition", "provider", 6, result.index("v{V}")),
        ask(6, "references", "west", 2, calls["west"].index("beta"), context={"includeDeclaration": True}),
        ask(7, "signatureHelp", "provider", 6, result.index("3")),
        message("shutdown", id=8), message("exit"),
    ], "--project", project)
    assert values[2] == location("provider", 0, local, "go1")
    assert values[3] == location("provider", 4, template, "s")
    assert values[4] == [location("provider", 4, template, "go{k}"), location("east", 2, calls["east"], "go1")]
    assert values[5] == location("provider", 5, capture, "v{V}")
    assert location("provider", 5, capture, "s.{V}") in values[6]
    assert values[7]["activeParameter"] == 1

    # The provider's worker and an unrelated caller label occupy the same row.
    fragment = ["signature Step(item:word)",
                "pub fragment Pick(place dst, syntax item,", "  syntax K)",
                "  act := fn(..Step,scale:word=3,v{K}:word=2):word",
                "    tmp := item +% v{K} +% {item}", "    return tmp",
                "  dst = act(item:9,v{K}:7)"]
    (project / "provider.vive").write_text("\n".join(fragment) + "\n")
    keep = "  keep := fn(localArg:word):word => n +% localArg"
    invoke = "  return keep(localArg:2)"
    for n, file in enumerate(("east", "west"), 1):
        (project / f"{file}.vive").write_text(
            'import "provider.vive" (Pick)\nfn spare(n:word):word\n'
            f"{keep}\n{invoke}\nfn go(n:word) -> result:word\n  value := n\n"
            f"  expand Pick(result,value,{n})\npub fn {file}():word => go(n:3)\n")
    values = session([
        message("initialize", {"capabilities": {}}, 1),
        open_file("provider"), open_file("east"), open_file("west"),
        ask(2, "definition", "east", 3, invoke.index("localArg")),
        ask(3, "definition", "provider", 6, fragment[6].index("act")),
        ask(4, "references", "provider", 6, fragment[6].index("item"), context={"includeDeclaration": True}),
        ask(5, "definition", "provider", 4, fragment[4].rindex("item")),
        ask(6, "definition", "provider", 6, fragment[6].index("v{K}")),
        ask(7, "definition", "provider", 5, fragment[5].index("tmp")),
        ask(8, "signatureHelp", "provider", 6, fragment[6].index(":7") + 1),
        message("shutdown", id=9), message("exit"),
    ], "--project", project)
    assert values[2] == location("east", 2, keep, "localArg")
    assert values[3] == location("provider", 3, fragment[3], "act")
    assert values[4] == [location("provider", n, fragment[n], key)
                          for n, key in [(3, "Step"), (4, "item"), (6, "item")]]
    assert values[5] == location("provider", 1, fragment[1], "item")
    assert values[6] == location("provider", 3, fragment[3], "v{K}")
    assert values[7] == location("provider", 4, fragment[4], "tmp")
    assert values[8]["activeParameter"] == 2

    # Two calls share the worker header. Only the default binds its bare read.
    manifest.write_text('[package]\nlanguage="1"\nname="rank"\nversion="1"\nsources=["rank.vive"]\n')
    maker = ["fragment Worker(place item, syntax name, syntax arg=item)",
             "  name := fn({arg}:word):word", "    chosen := item",
             "    worker := fn(x:word):word => chosen +% x", "    return worker(0)",
             "pub fn before():word => first(item:5)", "fn first(item:word):word => item",
             "pub fragment Fixed(place source, syntax name)", "  expand Worker(source,name)",
             "pub fragment Make(place source, syntax name, syntax label)", "  expand Worker(source,name,label)"]
    rank = ['import "maker.vive" (Fixed, Make, before)', "pub fn main():word", "  saved := before()",
            "  expand Fixed(saved, first)", "  expand Make(saved, second, item)",
            "  a := first(item:13)", "  return a +% second(item:17)"]
    (project / "maker.vive").write_text("\n".join(maker) + "\n")
    (project / "rank.vive").write_text("\n".join(rank) + "\n")
    refs = {"includeDeclaration": False}
    values = session([
        message("initialize", {"capabilities": {}}, 1), open_file("maker"), open_file("rank"),
        ask(2, "definition", "maker", 5, maker[5].index("first")),
        ask(3, "definition", "rank", 6, rank[6].index("second")),
        ask(4, "references", "rank", 5, rank[5].index("item"), context=refs),
        ask(5, "references", "rank", 6, rank[6].index("item"), context=refs),
        ask(6, "definition", "maker", 3, maker[3].index("chosen")),
        message("shutdown", id=7), message("exit"),
    ], "--project", project)
    assert values[2] == location("maker", 6, maker[6], "first")
    assert values[3] == location("maker", 1, maker[1], "name")
    use = location("maker", 2, maker[2], "item")
    assert use in values[4] and len(values[4]) == 2
    assert values[5] == [location("rank", 6, rank[6], "item")]
    assert values[6] == location("maker", 2, maker[2], "chosen")

    # A private worker in another file must not supply the caller's places.
    (project / "other.vive").write_text("module other\npub fn ping():word => 1\nfn same(Rank:u8):u8\n"
                                        "  identity := fn(n:u8):u8 => n\n  return identity(Rank)\n")
    rank = """import other (ping)
pub domain Rank = 0..9
fn same(x:Rank):Rank
  if x > 0
    x := x
    return x
  extern := fn(n:Rank):Rank
    kept:Rank := n
    return kept
  kept := extern(n:x)
  return kept
fn read(Rank:word):Rank
  let r:Rank
  r = Rank(Rank)
  return r
record Entry value:Rank derive copy forget
record Job value:word derive copy forget
signature Input(value:word)
fragment Read(place dst, place item, syntax key=item)
  worker := fn(..{key}:Input):word
    return {item}.value +% item.value +% {key}.value
  dst = worker(23)
pub fn grouped() -> result:word
  job := Job(11)
  expand Read(result,job,item)
"""
    (project / "rank.vive").write_text(rank)
    rows = rank.splitlines()
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("rank"),
        ask(2, "definition", "rank", 11, rows[11].rindex("Rank")),
        ask(3, "hover", "rank", 13, rows[13].index("Rank")),
        ask(4, "definition", "rank", 15, rows[15].index("Rank")),
        ask(5, "definition", "rank", 2, rows[2].index("Rank")),
        ask(6, "definition", "rank", 5, rows[5].index("x")),
        ask(7, "definition", "rank", 12, rows[12].index("Rank")),
        ask(8, "definition", "rank", 8, rows[8].index("kept")),
        ask(9, "definition", "rank", 10, rows[10].index("kept")),
        ask(10, "references", "rank", 16, rows[16].index("value"), context={"includeDeclaration": True}),
        ask(11, "definition", "rank", 20, rows[20].index("item.value") + len("item.")),
        ask(12, "definition", "rank", 20, rows[20].index("key")),
        ask(13, "definition", "rank", 20, rows[20].rindex("value")),
        message("shutdown", id=14), message("exit"),
    ]):
        # The caller supplied a group name that also names a captured record.
        assert values[12] == values[13] == location("rank", 19, rows[19], "{key}")
        assert values[11] == location("rank", 16, rows[16], "value")
        assert values[10] == [values[11], *(location("rank", 20, rows[20], path)
                                            for path in ("{item}.value", "item.value"))]
        assert values[9]["range"]["start"] == at(9, 2), values[9]
        assert values[8]["range"]["start"] == at(7, 4), values[8]
        assert values[7] == values[5] == values[4] == values[2], values
        assert values[6]["range"]["start"] == at(4, 4), values[6]
        assert values[2]["range"]["start"] == at(1, 11), values[2]
        assert "domain Rank = 0 ..= 8" in values[3]["contents"]["value"], values[3]

    # Header discovery for a manifest root must see its unsaved imports.
    manifest.write_text('[package]\nlanguage="1"\nname="buffers"\nversion="1"\n'
                        '[[module]]\nname="app"\nsources=["caller.vive"]\n')
    (project / "caller.vive").write_text("fn use(x:word):word => x\n")
    use = "fn use(x:word):word => plus(x)"
    imports = 'import fresh (plus), fresh as a, "fresh.vive" as b'
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1),
        open_file("fresh", "codes Tags\n  module fake\nmodule fresh\npub fn plus(x:word):word => x +% 17\n"),
        open_file("caller", imports + "\n" + use + "\n"),
        ask(2, "definition", "caller", 1, use.index("plus")),
        ask(3, "references", "caller", 0, imports.index('"'), context={"includeDeclaration": True}),
        message("shutdown", id=4), message("exit"),
    ]):
        assert values[2]["uri"] == doc("fresh")["uri"], values[2]
        sites = [7, imports.index("fresh as"), imports.index("a,"), imports.index('"'), len(imports) - 1]
        assert [(r["uri"], r["range"]["start"]) for r in values[3]] == [
            (doc("fresh")["uri"], at(2, 7)), *((doc("caller")["uri"], at(0, k)) for k in sites)]

    # File imports can offer the same spelling. Only the open import
    # supplies the short name, even in a raw procedure with no fn body.
    cell = "pub record Cell<T> value:T other:T count:word word:T derive copy forget"
    (project / "west.vive").write_text(f"module west\npub fn value(x:word):word => x\n{cell}\n")
    page = "  pub record Page{j} value{j}:word last:word derive copy forget"
    packet = "  pub packed Packet{j} item{j}:u16be"
    subset = "    if x in p.Color1::[Red]"
    palette = "  pub codes Color{j} = Red Green{j}"
    paint = "  pub fn paint{j}():word => Color{j}::Green{j}"
    get = ("fn get(a:p.Page1,b:Page1,c:bytes<p.Packet1>):word => "
           "a.value1 +% a.last +% b.last +% c.item1[0] +% p.Color1::Green1 +% Color1::Green1")
    (project / "point.vive").write_text("module point\npub record Item n:word derive copy forget\n"
                                        f"pub family Pages j\n{page}\n{packet}\n{palette}\n{paint}\ninstantiate Pages 1\n")
    (project / "east.vive").write_text("module east\nimport point as p\n"
                                       "pub record Cell item:p.Item\npub fn value(y:word):word => y\n"
                                       f"instantiate p.Pages 1\n{get}\n"
                                       f"static for Red in [Green1]\n  fn select(x:word):word\n{subset}\n"
                                       "      return p.Color1::Red\n    return x\n")
    source = ("import west (value)\nimport east as d\nproc pick in d:d.Cell x:word a?:word b?:word ok = a b err =\n"
              "  call value x a ?\n  call d.value a b ?\n  return ok\nend\n")
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("west"), open_file("caller", source),
        ask(2, "references", "west", 1, 7, context={"includeDeclaration": False}),
        ask(3, "definition", "caller", 4, 7), ask(4, "definition", "caller", 4, 9),
        ask(5, "hover", "caller", 2, 17), ask(6, "hover", "caller", 4, 9),
        open_file("east"), ask(7, "definition", "east", 5, get.index("value1")),
        ask(8, "references", "east", 5, get.rindex("last"), context={"includeDeclaration": True}),
        ask(9, "definition", "east", 5, get.index("item1")),
        open_file("point"), ask(10, "references", "point", 3, page.index("value"), context={"includeDeclaration": True}),
        ask(11, "references", "point", 3, page.index("Page"), context={"includeDeclaration": False}),
        ask(12, "references", "east", 8, subset.index("Red"), context={"includeDeclaration": True}),
        message("shutdown", id=13), message("exit"),
    ]):
        assert [(r["uri"], r["range"]["start"]) for r in values[2]] == [(doc("caller")["uri"], at(0, 13)), (doc("caller")["uri"], at(3, 7))]
        assert values[3]["uri"] == values[4]["uri"] == doc("east")["uri"]
        assert values[3]["range"]["start"] == at(0, 7) and values[4]["range"]["start"] == at(3, 7)
        assert values[5]["contents"]["value"] == "pub record d.Cell item:point.Item", values[5]
        assert values[6]["contents"]["value"] == "d.value(y: word) -> word", values[6]
        # Both modules instantiate the same name and source range for last.
        assert values[7] == location("point", 3, page, "value{j}"), values[7]
        assert values[8] == [location("point", 3, page, "last"), location("east", 5, get, "b.last")], values[8]
        assert values[9] == location("point", 4, packet, "item{j}"), values[9]
        assert values[10] == [values[7], location("east", 5, get, "a.value1")], values[10]
        assert values[11] == [location("east", 5, get, "p.Page1")], values[11]
        colors = [location("point", 5, palette, "Green{j}"), location("point", 6, paint, "Green{j}"),
                  location("east", 5, get, "Green1"), location("east", 8, subset, "Red")]
        assert len(values[12]) == len(colors) and all(site in values[12] for site in colors), values[12]

    # The same dotted spelling can name both the callee and its argument.
    call = "fn pick(d:&d.Cell<word>):word => d.value(d.value +% d.other +% d.word)"
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("west"),
        open_file("caller", "import west as d\n" + call + "\n"),
        ask(2, "references", "west", 1, 7, context={"includeDeclaration": False}),
        ask(3, "definition", "caller", 1, call.rindex("d.value")),
        ask(4, "hover", "caller", 1, call.rindex("value")),
        ask(5, "references", "west", 2, 21, context={"includeDeclaration": False}),
        ask(6, "references", "west", 2, 30, context={"includeDeclaration": False}),
        ask(7, "definition", "caller", 1, call.rindex("word")),
        message("shutdown", id=8), message("exit"),
    ]):
        for i, start in [(2, call.index("d.value")), (5, call.rindex("d.value")), (6, call.index("d.other"))]:
            assert [(r["uri"], r["range"]["start"]) for r in values[i]] == [(doc("caller")["uri"], at(1, start))]
        assert values[3]["range"]["start"] == at(1, 8) and values[3]["uri"] == doc("caller")["uri"]
        assert values[4]["contents"]["value"] == "value: word", values[4]
        assert values[7]["range"]["start"] == at(2, cell.index("word:")), values[7]

    # Three nominal Rows, two aliases and one type known only through a field.
    local = "fn add(a:Row, b:source.Row):word => a.x +% b.item.x"
    caller = "pub fn sum(c:Row, d:q.Row):word => add(c,d) +% source.last(d.item,d.item)"
    nested = "pub fn read(box:&q.Wrap<q.Row>):word => box.body.item.x"
    child = "pub opaque record Child<T> read score:T read len:word hidden:word"
    resident = "pub fn score(q:&cell<q.Pair<u8>>, n:q.score):word => word(q.score) +% word(q.right.score) +% q[0].len"
    score_col = resident.index("word(q.score)") + len("word(q.")
    files = {
        "leaf": f"pub record Row x:word derive copy forget\npub fn x(n:word):word => n\n{child}",
        "box": "import leaf as l\npub record Row item:l.Row derive copy forget\npub fn last(a b:l.Row):word => b.x\n"
               "pub record Wrap<T> body:T\npub record Pair<T> left(*):l.Child<T> right:l.Child<u16>\npub type score = u64",
        "main": f"import box as source\nimport box as q\npub record Row x:word\n{local}\n{caller}\n{nested}\n{resident}",
    }
    for name, body in files.items():
        (project / (name + ".vive")).write_text(f"module {name}\n{body}\n")
    manifest.write_text('[package]\nlanguage="1"\nname="rows"\nversion="1"\n' + "".join(
        f'[[module]]\nname="{name}"\nsources=["{name}.vive"]\n' for name in files))
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("main"),
        ask(2, "hover", "main", 5, caller.index("add")),
        ask(3, "hover", "main", 4, local.index(".Row") + 1),
        ask(4, "signatureHelp", "main", 5, caller.rindex("d.item")),
        ask(5, "definition", "main", 4, local.rindex("x")),
        ask(6, "completion", "main", 5, caller.index("add")),
        ask(7, "hover", "main", 6, nested.index(".body") + 1),
        ask(8, "completion", "main", 6, nested.index(".body") + 1),
        ask(9, "definition", "main", 6, nested.rindex("x")),
        ask("child", "definition", "main", 7, score_col),
        ask("alias", "completion", "main", 7, resident.index(".score") + 1),
        ask("index", "definition", "main", 7, resident.index(".len") + 1),
        ask("resident", "completion", "main", 7, score_col),
        ask("sibling", "hover", "main", 7, resident.rindex("score")),
        message("shutdown", id=10), message("exit"),
    ]):
        assert values[2]["contents"]["value"] == "add(a: Row, b: q.Row) -> word", values[2]
        assert values[3]["contents"]["value"] == "pub record q.Row item:leaf.Row derive copy forget", values[3]
        assert values[4]["signatures"][0]["label"] == "source.last(a: leaf.Row, b: leaf.Row) -> word", values[4]
        assert values[5]["uri"] == doc("leaf")["uri"], values[5]
        labels = {v["label"] for v in values[6]}
        assert {"source.Row", "q.Row"} <= labels and "leaf.Row" not in labels, labels
        assert values[7]["contents"]["value"] == "body: q.Row", values[7]
        assert [(v["label"], v["detail"]) for v in values[8]] == [("box.body", "body: q.Row")], values[8]
        assert values[9] == values[5], values[9]
        assert values["child"] == location("leaf", 3, child, "score"), values["child"]
        assert values["index"] == location("leaf", 3, child, "len"), values["index"]
        assert any(v["label"] == "q.score" and "u64" in v["detail"] for v in values["alias"]), values["alias"]
        fields = {v["label"]: v["detail"] for v in values["resident"]}
        assert fields["q.score"] == "score: u8" and not {"q.len", "q.hidden"} & fields.keys(), fields
        assert values["sibling"]["contents"]["value"] == "score: u16", values["sibling"]

    # Packing the transitive provider removes its links while preserving
    # hover and completion for the fields the caller can still read.
    leaf = project / "leaf"
    leaf.mkdir()
    (project / "leaf.vive").rename(leaf / "leaf.vive")
    box = project / "box.vive"
    box.write_text(box.read_text().replace("import leaf as l", "import leaf.leaf as l"))
    unit = '[[module]]\nname="leaf"\nsources=["leaf.vive"]\n'
    (leaf / "vive.toml").write_text('[package]\nlanguage="1"\nname="leaf"\nversion="1"\n' + unit)
    subprocess.run([HERE.parents[3] / "vive", "package", "pack", leaf, "--cache", leaf / "cache",
                    "-o", project / "leaf.vpkg"], check=True, stdout=subprocess.DEVNULL)
    manifest.write_text(manifest.read_text().replace(unit, '[dependencies]\nleaf="leaf.vpkg"\n'))
    values = session([
        message("initialize", {"capabilities": {}}, 1), open_file("main"),
        ask(2, "hover", "main", 6, nested.rindex("x")),
        ask(3, "completion", "main", 6, nested.rindex("x")),
        ask(4, "definition", "main", 6, nested.rindex("x")),
        ask("score", "hover", "main", 7, score_col),
        message("shutdown", id=5), message("exit"),
    ], "--project", project)
    assert values[2]["contents"]["value"] == "x: word" and values[4] is None, values
    assert [v["label"] for v in values[3]] == ["box.body.item.x"], values[3]
    assert values["score"]["contents"]["value"] == "score: u8", values["score"]

    # A packed qualifier has a name but no source site, even when the
    # caller also uses that name for a parameter.
    call = "pub fn read(l:&l.Row):word => l.x(l.x)"
    values = session([
        message("initialize", {"capabilities": {}}, 1),
        open_file("main", "module main\nimport leaf.leaf as l\n" + call + "\n"),
        ask(2, "definition", "main", 2, call.index("l.x")),
        ask(3, "hover", "main", 2, call.rindex("x")),
        ask(4, "hover", "main", 2, call.index("l.x")),
        message("shutdown", id=5), message("exit"),
    ], "--project", project)
    assert values[2] is None and values[4]["contents"]["value"] == "module leaf.leaf", values
    assert values[3]["contents"]["value"] == "x: word", values

    manifest.write_text(manifest.read_text().replace('leaf="leaf.vpkg"', 'leaf="leaf"'))
    header = "  pub fn read{k}(..Input):word => value"
    provider = (leaf / "leaf.vive").read_text() + "\npub signature Input(value:word)\npub family Read k\n" + header + "\n"
    call = "pub fn read():word => read1(value:3) +% l.read1(value:4)"
    values = session([
        message("initialize", {"capabilities": {}}, 1),
        open_file("leaf/leaf", provider + "instantiate Read 1\n"),
        open_file("main", "module main\nimport leaf.leaf as l\ninstantiate l.Read 1\n" + call + "\n"),
        ask(2, "definition", "main", 3, call.index("read1")),
        ask(3, "definition", "main", 3, call.index("value")),
        ask(4, "references", "main", 3, call.index("value"), context={"includeDeclaration": False}),
        message("shutdown", id=5), message("exit"),
    ], "--project", project)
    for key, token in [(2, "read{k}"), (3, "Input")]:
        assert values[key] == location("leaf/leaf", provider.count("\n") - 1, header, token), values[key]
    assert values[4] == [location("main", 3, call, "value")], values[4]

    # Lowering replaces the child inputs with one owner and two bounds each.
    manifest.write_text('[package]\nlanguage="1"\nname="cuts"\nversion="1"\nsources=["cuts.vive"]\n')
    public = "pub fn choose(edit left right:mutslice<word>) -> count:word => right.len"
    private = "fn more(edit child:mutslice<word>, extra:word) -> count:word => extra +% child.len"
    (project / "cuts.vive").write_text(public + "\n" + private + "\n")
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("cuts"),
        ask(2, "definition", "cuts", 0, public.rindex("right")),
        ask(3, "completion", "cuts", 0, public.index(".len") + 1),
        ask(4, "hover", "cuts", 1, private.rindex("child")),
        ask(5, "definition", "cuts", 1, private.rindex("extra")),
        message("shutdown", id=6), message("exit"),
    ]):
        assert values[2]["range"]["start"] == at(0, public.index("right")), values[2]
        assert {s["label"] for s in values[3]} == {"right.len"}, values[3]
        assert values[4]["contents"]["value"] == "child: mutslice<word>", values[4]
        assert values[5]["range"]["start"] == at(1, private.index("extra")), values[5]

    # A retained shared reference can pass through a range. A loan of
    # a copy must stay distinct from borrowing the original field.
    manifest.write_text('[package]\nlanguage = "1"\nname = "places"\nversion = "1"\nsources = ["forward.vive"]\n')
    source = (HERE / "forward.vive").read_text()
    source += "fn inline_borrow(src:&Pair) -> result:word => joined(&src.first, src.second)\n"
    inline = len(source.splitlines())
    (project / "forward.vive").write_text(source)
    stream = [message("initialize", {"capabilities": {}}, 1), message("initialized", {}), open_file("forward")]
    for entry, line in [("copy", 13), ("relay", 15), ("inline_borrow", inline)]:
        stream.append(message("vive/inspect", {
            "textDocument": {**doc("forward"), "version": 1}, "entry": entry, "position": at(line - 1, 2),
            "shorten": True,
        }, line))
    stream += [message("shutdown", id=2), message("exit")]
    proc = subprocess.run([SERVER, "--project", project], input=b"".join(stream), capture_output=True, check=True)
    values = {m["id"]: m["result"] for m in replies(BytesIO(proc.stdout)) if "id" in m}
    assert values[13]["shorter"]["trial"]["line"].strip() == "return joined(..src)"
    assert "shorter" not in values[inline]
    assert values[15]["shorter"]["trial"]["line"].strip() == "return joined(..)"

    # An archived caller carries the old table. An unsaved edit to the
    # source supplier still changes the buyer's pinned table.
    rates = project / "rates"
    rates.mkdir()
    spec = '[package]\nlanguage="1"\nversion="1"\n'
    (rates / "vive.toml").write_text(spec + 'name="rates"\n')
    supplier = "pub fn fee():word => base[0]\npub table prices u16\n  3\ntable base u8\n  4\n"
    (rates / "lib.vive").write_text(supplier)
    (leaf / "vive.toml").write_text(spec + 'name="leaf"\n[dependencies]\nrates="../rates"\n')
    (leaf / "lib.vive").write_text("import rates (prices,fee)\npub fn prior():word\n"
                                   "  i:word := 0\n  invoke prices i ?\n  return i +% fee()\n")
    subprocess.run([HERE.parents[3] / "vive", "package", "pack", leaf, "--cache", leaf / "cache",
                    "-o", project / "leaf.vpkg"], check=True, stdout=subprocess.DEVNULL)
    manifest.write_text(spec + 'name="buyer"\ncontract="pin.json"\n[dependencies]\nleaf="leaf.vpkg"\nrates="rates"\n')
    call = "pub fn quote():word => fee() +% prior()"
    (project / "lib.vive").write_text("pub import rates (prices,fee)\nimport leaf (prior)\n" + call + "\n")
    (project / "pin.json").write_text('{"prices":{"table":{"name":"rates@1::prices","type":"u16","length":1,"cells":["3"]}}}')
    values = session([
        message("initialize", {"capabilities": {}}, 1), open_file("lib"),
        ask(2, "definition", "lib", 2, call.index("fee")), message("shutdown", id=3), message("exit"),
    ], "--project", project)
    assert values[2] == location("rates/lib", 0, supplier, "fee"), values[2]

    def buyer_reports(*edits, target="lib"):
        stream = [message("initialize", {"capabilities": {}}, 1), open_file("lib"), *edits,
                  message("shutdown", id=2), message("exit")]
        proc = subprocess.run([SERVER, "--project", project], input=b"".join(stream), capture_output=True, check=True)
        return [m["params"]["diagnostics"] for m in replies(BytesIO(proc.stdout))
                if m.get("method") == "textDocument/publishDiagnostics" and m["params"]["uri"] == doc(target)["uri"]]

    reports = buyer_reports(open_file("rates/lib", supplier.replace("  3", "  7")))
    assert reports[0] == [] and any("prices.table changed" in d["message"] for d in reports[-1]), reports

    # The two opaque lookups can have the same native code but disagree on width.
    command = [HERE.parents[3] / "vive", "package"]
    manifest.write_text(spec + 'name="buyer"\n[dependencies]\nleaf="leaf.vpkg"\nrates="rates.vpkg"\n')
    for width, label in (("u16", "rates@1/lib.vive::prices"), ("u8", "private table in 'rates@1/lib.vive'")):
        (rates / "lib.vive").write_text(supplier.replace(width, "u64"))
        subprocess.run([*command, "pack", rates, "--cache", leaf / "cache", "-o", project / "rates.vpkg"],
                       check=True, stdout=subprocess.DEVNULL)
        output = project / "buyer.vpkg"
        cli = subprocess.run([*command, "pack", project, "--cache", leaf / "cache", "-o", output],
                             capture_output=True, text=True)
        assert cli.returncode == 1 and label in cli.stderr and not output.exists(), cli.stderr
        assert any("rates@1/lib.vive" in d["message"] for d in buyer_reports()[-1])

    # Only the buyer's expansion exposes an unbound name in the supplier.
    (rates / "lib.vive").write_text("pub fragment Put(place dst)\n  dst = secret\n")
    (project / "lib.vive").write_text("import rates (Put)\npub fn use():word\n"
                                      "  secret := 3\n  x := 0\n  expand Put(x)\n  return x\n")
    subprocess.run([*command, "pack", rates, "-o", project / "rates.vpkg"],
                   check=True, stdout=subprocess.DEVNULL)
    for dependency, target in (("rates", "rates/lib"), ("rates.vpkg", "lib")):
        manifest.write_text(spec + f'name="buyer"\n[dependencies]\nrates="{dependency}"\n')
        issue, = buyer_reports(target=target)[-1]
        assert issue["code"] == "S_NAME" and "secret" in issue["message"], issue
        if dependency == "rates":
            assert issue["range"]["start"] == at(1, 8), issue
        else:
            assert "rates@1/lib.vive:2:9" in issue["message"], issue

    print("Mixed project LSP signatures, cross-file definitions and overlay diagnostics passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp).resolve() / "sample🌱")
