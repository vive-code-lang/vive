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
        ask(2, "definition", "client", 1, 15),
        ask(3, "definition", "policy", 2, 12),
        ask(10, "definition", "client", 1, 7),
        ask(4, "signatureHelp", "policy", 2, 22),
        ask(5, "hover", "policy", 3, 34),
        message("vive/checkBodyEdit", {
            "textDocument": {**doc("policy"), "version": 1}, "entry": "valid", "text": "{ return false; }",
        }, 6),
        message("vive/inspect", {
            "textDocument": {**doc("client"), "version": 1}, "entry": "accept", "position": at(1, 2),
            "trials": ["call packet.valid input index answer ?", "call packet.valid input missing answer ?"],
        }, 9),
        open_file("reader", reader.replace("input index u32le", "input missing u32le")),
        message("textDocument/didClose", {"textDocument": doc("reader")}),
        ask(7, "definition", "policy", 2, 12),
        message("shutdown", id=8), message("exit"),
    ]
    proc = subprocess.run([SERVER, "--project", project], input=b"".join(stream), capture_output=True)
    assert proc.returncode == 0, proc.stderr
    messages = list(replies(BytesIO(proc.stdout)))
    assert not [m for m in messages if "error" in m], messages
    values = {m["id"]: m["result"] for m in messages if "id" in m}
    assert values[2]["uri"] == doc("policy")["uri"] and values[2]["range"]["start"] == at(1, 11), values[2]
    assert values[3]["uri"] == doc("reader")["uri"] and values[3]["range"]["start"] == at(0, 11), values[3]
    assert values[10] == {**doc("interface"), "range": {"start": at(0, 7), "end": at(0, 13)}}, values[10]
    assert "Read" in values[4]["signatures"][0]["label"] and values[4]["activeParameter"] == 1, values[4]
    assert "Word" in values[5]["contents"]["value"] and "mixed_" not in values[5]["contents"]["value"], values[5]
    assert values[6]["documentChanges"][0]["edits"][0]["newText"] == "{ return false; }"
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
            before = response(ask(2, "definition", "client", 1, 15), 2)
            assert before["uri"] == first.as_uri(), before
            alias.unlink()
            alias.symlink_to(second)
            server.stdin.write(message("workspace/didChangeWatchedFiles", {"changes": [{"uri": alias.as_uri(), "type": 2}]}))
            after = response(ask(3, "definition", "client", 1, 15), 3)
            assert after["uri"] == second.as_uri(), after

            server.stdin.write(open_file("policy", "\n" + second.read_text()))
            target = response(ask(4, "definition", "policy", 3, 17), 4)
            assert target == {"uri": second.as_uri(), "range": {"start": at(2, 17), "end": at(2, 22)}}, target
            value = response(ask(5, "hover", "policy", 3, 17), 5)
            assert value["contents"]["value"] == "input: Bytes", value
            call = response(ask(6, "definition", "policy", 3, 12), 6)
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
    invalid = "\n" * 7 + second.read_text().replace("read(input", "read(unknown")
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
    assert issue["range"] == {"start": at(9, 15), "end": at(9, 22)}, issue
    assert issue["code"] == "S_NAME" and "unknown" in issue["message"], issue
    assert physical["uri"] == doc(core)["uri"] and physical["version"] == 19, physical
    assert "missing" in physical["diagnostics"][0]["message"], physical

    # Module qualifiers and their members follow the same source aliases
    # in a package and when the importer is checked on its own.
    modules = ["arithmetic", "middle"]
    for name in modules:
        shutil.copy(HERE / f"{name}.vive", project)
    manifest.write_text('[package]\nlanguage = "1"\nname = "aliases"\nversion = "1"\n' + "".join(
        f'[[module]]\nname = "{name}"\nsurface = ["{name}.vive"]\n' for name in modules))
    with (project / "middle.vive").open("a") as src:
        src.write("pub a(x:Bool) -> Bool { return x; }\npub use_a(x:Bool) -> Bool { return a(x); }\n")
    stream = [
        message("initialize", {"capabilities": {}}, 1), open_file("arithmetic"), open_file("middle"),
        ask(2, "references", "arithmetic", 0, 7, context={"includeDeclaration": False}),
        ask(3, "definition", "middle", 3, 11),
        ask(4, "definition", "middle", 6, 35),
        message("shutdown", id=5), message("exit"),
    ]
    for values in both_modes(stream):
        assert [r["range"]["start"] for r in values[2]] == [at(1, 7), at(1, 21), at(2, 16), at(2, 27), at(3, 9)]
        assert values[3]["uri"] == doc("arithmetic")["uri"] and values[3]["range"]["start"] == at(2, 4)
        assert values[4]["uri"] == doc("middle")["uri"] and values[4]["range"]["start"] == at(5, 4)

    # Labels name the provider's places even when a destination repeats
    # the label or an earlier type annotation.
    exits = ") -> value:word ! word:word {"
    call = "  if try a.read(x:x, value:value, word:\n    word) {"
    (project / "arithmetic.vive").write_text("module arithmetic;\npub fn read(\n  x:word\n"
        f"{exits}\n  if !x {{ fail 9; }}\n  return x;\n}}\n")
    (project / "middle.vive").write_text("module middle;\nimport arithmetic as a;\npub fn use(x:word) -> word {\n"
        f"{call}\n    return value;\n  }}\n  return word;\n}}\n")
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("arithmetic"), open_file("middle"),
        ask(2, "definition", "middle", 3, call.index("x:")),
        ask(3, "definition", "middle", 3, call.index("word:")),
        ask(4, "definition", "middle", 7, len("  return ")),
        ask(5, "references", "arithmetic", 3, exits.index("value"), context={"includeDeclaration": False}),
        ask(6, "references", "middle", 5, len("    return "), context={"includeDeclaration": False}),
        message("shutdown", id=7), message("exit"),
    ]):
        for n, file, start in [(2, "arithmetic", at(2, 2)), (3, "arithmetic", at(3, exits.index("word:"))),
                               (4, "middle", at(4, 4))]:
            assert values[n]["uri"] == doc(file)["uri"] and values[n]["range"]["start"] == start, values[n]
        assert [r["range"]["start"] for r in values[5]] == [at(3, call.index("value"))], values[5]
        assert [r["range"]["start"] for r in values[6]] == [at(5, len("    return "))], values[6]

    # With only frame procedures, the compiler retains no value module.
    (project / "arithmetic.vive").write_text("module arithmetic;\npub fn increment(x:word) -> y:word { return x +% 1; }\n")
    (project / "middle.vive").write_text("module middle;\nimport arithmetic as a;\n"
                                       "pub fn calculate(x:word) -> y:word {\n  return a.increment(x)?;\n}\n")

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
    manifest.write_text(manifest.read_text().replace('surface = ["middle.vive"]', 'core = ["middle.vive"]'))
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

    # File-private helpers also take precedence after another file
    # publishes a procedure with the same spelling.
    (project / "vive.toml").write_text("""[package]
language = "1"
name = "helpers"
version = "1"

[[module]]
name = "helpers"
core = ["alias.vive", "right.vive"]
surface = ["logical.vive"]
""")
    helper = """private proc h in arg:word out?:word ok = out err =
  set out {value}
  return ok
end
proc {name} in h:word out?:word ok = out err =
  call h h out ?
  return ok
end
"""
    (project / "left.vive").write_text(helper.format(name="left", value=4))
    (project / "alias.vive").symlink_to("left.vive")
    right = helper.format(name="right", value=13)
    (project / "right.vive").write_text(right)
    logical = "module helpers;\nh(x:Bool)->Bool {return x;}\npub logical(x:Bool)->Bool {return h(x);}\n"
    (project / "logical.vive").write_text(logical)
    stream = [
        message("initialize", {"capabilities": {}}, 1), message("initialized", {}),
        open_file("left"), open_file("right"), open_file("logical"),
        ask(2, "definition", "left", 5, 7),
        ask(3, "definition", "right", 5, 7),
        ask(4, "definition", "logical", 2, logical.splitlines()[2].index("h(")),
        message("textDocument/didChange", {
            "textDocument": {**doc("right"), "version": 2},
            "contentChanges": [{"text": right.removeprefix("private ")}],
        }),
        ask(5, "definition", "left", 5, 7),
        ask(6, "definition", "right", 5, 7),
        ask(7, "definition", "left", 5, 9),
        message("shutdown", id=8), message("exit"),
    ]
    proc = subprocess.run([SERVER, "--project", project], input=b"".join(stream), capture_output=True)
    assert proc.returncode == 0, proc.stderr
    values = {m["id"]: m["result"] for m in replies(BytesIO(proc.stdout)) if "id" in m}
    for id, name, line, column in [(2, "left", 0, 13), (3, "right", 0, 13), (4, "logical", 1, 0),
                                   (5, "left", 0, 13), (6, "right", 0, 5), (7, "left", 4, 13)]:
        expected_range = {"start": at(line, column), "end": at(line, column + 1)}
        assert values[id] == {"uri": doc(name)["uri"], "range": expected_range}, values[id]

    # Diagnostic headers start at the keyword. Definition links point
    # to the name, even after intervening comments or a line break.
    (project / "vive.toml").write_text("""[package]
language = "1"
name = "headers"
version = "1"

[[module]]
name = "headers"
surface = ["braces.vive"]
""")
    braces = """module headers;
pub proc
// explanation
/*😀*/ ad
  `just`(x:word, out?:word) ok(=,out) err(=) { x = x +% 1; return ok(out = x); }
pub proc proc(x:word, out?:word) ok(=,out) err(=) { x = x +% 2; return ok(out = x); }
pub proc score(val x:word, out?:word) ok(=,out) err(=) { return ok(out = adjust(x) +% proc(x)); }
"""
    (project / "braces.vive").write_text(braces)
    calls = braces.splitlines()[-1]
    stream = [
        message("initialize", {"capabilities": {}}, 1), message("initialized", {}),
        open_file("braces"),
        ask(2, "definition", "braces", 6, calls.index("adjust(")),
        ask(3, "definition", "braces", 6, calls.index("proc(")),
        message("shutdown", id=4), message("exit"),
    ]
    for values in both_modes(stream):
        for id, start, end in [(2, at(3, 7), at(4, 8)), (3, at(5, 9), at(5, 13))]:
            assert values[id] == {"uri": doc("braces")["uri"], "range": {"start": start, "end": end}}, values[id]

    # Short procedure names shadow the enclosing file only in their namespace.
    manifest.write_text('[package]\nlanguage = "1"\nname = "names"\nversion = "1"\nsources = ["names.vive"]\n')
    names = """fn value(x:word) -> y:word => x
namespace alpha
  fn value(value:word) -> y:word => value
  fn one(value:word) -> y:word => value(value)?

fn two(x:word) -> y:word => alpha_value(x)?
fn three(x:word) -> y:word => value(x)?
namespace numbers
  static for i in [1, 2]
    fn pick{i}(x:word) -> y:word => x
  fn probe(x:word) -> y:word => pick1(pick2(x)?)?
methods word_read as read
calls numbers: pick2
calls alpha: one
fn last(x:word) -> y:word => pick2(one(x)?)?
codes Tags
namespace alpha
end
fn plain(x:word) -> y:word => value(x)?
fn word_read(x:word) -> y:word => x
fn observe(x:word) -> y:word => x.read()?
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
        ask(8, "definition", "names", 14, names.splitlines()[14].index("pick2")),
        ask(9, "definition", "names", 14, names.splitlines()[14].index("one(")),
        ask(10, "references", "names", 2, 11, context={"includeDeclaration": False}),
        ask(11, "definition", "names", 3, col + len("value(")),
        ask(12, "definition", "names", 18, names.splitlines()[18].index("value(")),
        ask(14, "definition", "names", 20, names.splitlines()[20].index("read(")),
        message("shutdown", id=13), message("exit"),
    ]
    for values in both_modes(stream):
        declared = {"start": at(2, 5), "end": at(2, 10)}
        assert values[2] == {**doc("names"), "range": declared}, values[2]
        assert [r["range"]["start"] for r in values[3]] == [
            at(3, col), at(5, names.splitlines()[5].index("alpha_value"))], values[3]
        assert "alpha_value" in values[4]["signatures"][0]["label"], values[4]
        outline = {s["name"]: s for s in values[5]}
        assert outline["alpha_value"]["selectionRange"] == declared
        assert outline["numbers_pick1"]["range"] == outline["numbers_pick2"]["range"]
        assert values[6]["range"] == {"start": at(9, 7), "end": at(9, 14)}, values[6]
        assert [r["range"]["start"] for r in values[7]] == [at(10, first)], values[7]
        assert values[8] == values[6], values[8]
        assert values[9]["range"]["start"] == at(3, 5), values[9]
        assert [r["range"]["start"] for r in values[10]] == [at(2, names.splitlines()[2].rindex("value"))]
        assert values[11]["range"]["start"] == at(3, names.splitlines()[3].index("value:"))
        assert values[12]["range"]["start"] == at(0, 3), values[12]
        assert values[14]["range"]["start"] == at(19, 3), values[14]

    # Annotations and checked conversions refer to the same numeric declaration.
    manifest.write_text('[package]\nlanguage="1"\nname="rank"\nversion="1"\nsources=["rank.vive"]\n')
    convert = "fn read(n:word):Rank => Rank(n)"
    (project / "rank.vive").write_text("pub domain Rank = 0..9\n" + convert + "\n")
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("rank"),
        ask(2, "definition", "rank", 1, convert.index("Rank")),
        ask(3, "hover", "rank", 1, convert.rindex("Rank")),
        message("shutdown", id=4), message("exit"),
    ]):
        assert values[2]["range"]["start"] == at(0, 11), values[2]
        assert "domain Rank = 0 ..= 8" in values[3]["contents"]["value"], values[3]

    # Header discovery for a manifest root must see its unsaved imports.
    manifest.write_text('[package]\nlanguage="1"\nname="buffers"\nversion="1"\n'
                        '[[module]]\nname="app"\ncore=["caller.vive"]\n')
    (project / "caller.vive").write_text("fn use(x:word) -> word = x\n")
    use = "fn use(x:word) -> word = plus(x)?"
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1),
        open_file("fresh", "fn plus(x:word) -> word = x +% 17\n"),
        open_file("caller", "imports fresh\n" + use + "\n"),
        ask(2, "definition", "caller", 1, use.index("plus")),
        message("shutdown", id=3), message("exit"),
    ]):
        assert values[2]["uri"] == doc("fresh")["uri"], values[2]

    # File imports can offer the same spelling. Only the open import
    # supplies the short name, even in a raw procedure with no fn body.
    cell = "pub record Cell<T> { value:T; other:T; count:word; word:T; }"
    (project / "west.vive").write_text(f"module west;\npub fn value(x:word) -> word = x;\n{cell}\n")
    (project / "point.vive").write_text("module point; pub struct Item { n:word; }\n")
    (project / "east.vive").write_text("module east; import point as p;\n"
                                       "pub record Cell { item:p.Item; }\npub fn value(y:word) -> word = y;\n")
    source = ("imports west\nimport east as d\nproc pick in d:d.Cell x:word a?:word b?:word ok = a b err =\n"
              "  call value x a ?\n  call d.value a b ?\n  return ok\nend\n")
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("west"), open_file("caller", source),
        ask(2, "references", "west", 1, 7, context={"includeDeclaration": False}),
        ask(3, "definition", "caller", 4, 7), ask(4, "definition", "caller", 4, 9),
        ask(5, "hover", "caller", 2, 17), ask(6, "hover", "caller", 4, 9),
        message("shutdown", id=7), message("exit"),
    ]):
        assert [(r["uri"], r["range"]["start"]) for r in values[2]] == [(doc("caller")["uri"], at(3, 7))]
        assert values[3]["uri"] == values[4]["uri"] == doc("east")["uri"]
        assert values[3]["range"]["start"] == at(0, 7) and values[4]["range"]["start"] == at(2, 7)
        assert values[5]["contents"]["value"] == "record d.Cell item:point.Item", values[5]
        assert values[6]["contents"]["value"] == "d.value(y: word) -> word", values[6]

    # The same dotted spelling can name both the callee and its argument.
    call = "fn pick(d:&d.Cell<word>) -> word = d.value(d.value +% d.other +% d.word)?"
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
    local = "fn add(a:Row, b:source.Row) -> word = a.x +% b.item.x;"
    caller = "pub fn sum(c:Row, d:q.Row) -> word = add(c,d)? +% source.last(d.item,d.item)?;"
    nested = "pub fn read(box:&q.Wrap<q.Row>) -> word = box.body.item.x;"
    files = {
        "leaf": "pub struct Row { x:word; }\npub fn x(n:word) -> word = n;",
        "box": "import leaf as l;\npub record Row { item:l.Row; }\npub fn last(a b:l.Row) -> word = b.x;\n"
               "pub record Wrap<T> { body:T; }",
        "main": f"import box as source; import box as q;\npub record Row {{ x:word; }}\n{local}\n{caller}\n{nested}",
    }
    for name, body in files.items():
        (project / (name + ".vive")).write_text(f"module {name};\n{body}\n")
    manifest.write_text('[package]\nlanguage="1"\nname="rows"\nversion="1"\n' + "".join(
        f'[[module]]\nname="{name}"\nsurface=["{name}.vive"]\n' for name in files))
    for values in both_modes([
        message("initialize", {"capabilities": {}}, 1), open_file("main"),
        ask(2, "hover", "main", 4, caller.index("add")),
        ask(3, "hover", "main", 3, local.index(".Row") + 1),
        ask(4, "signatureHelp", "main", 4, caller.rindex("d.item")),
        ask(5, "definition", "main", 3, local.rindex("x")),
        ask(6, "completion", "main", 4, caller.index("add")),
        ask(7, "hover", "main", 5, nested.index(".body") + 1),
        ask(8, "completion", "main", 5, nested.index(".body") + 1),
        ask(9, "definition", "main", 5, nested.rindex("x")),
        message("shutdown", id=10), message("exit"),
    ]):
        assert values[2]["contents"]["value"] == "add(a: Row, b: q.Row) -> word", values[2]
        assert values[3]["contents"]["value"] == "record q.Row item:leaf.Row", values[3]
        assert values[4]["signatures"][0]["label"] == "source.last(a: leaf.Row, b: leaf.Row) -> word", values[4]
        assert values[5]["uri"] == doc("leaf")["uri"], values[5]
        labels = {v["label"] for v in values[6]}
        assert {"source.Row", "q.Row"} <= labels and "leaf.Row" not in labels, labels
        assert values[7]["contents"]["value"] == "body: q.Row", values[7]
        assert [(v["label"], v["detail"]) for v in values[8]] == [("box.body", "body: q.Row")], values[8]
        assert values[9] == values[5], values[9]

    # Packing the transitive provider removes its links while preserving
    # hover and completion for the fields the caller can still read.
    leaf = project / "leaf"
    leaf.mkdir()
    (project / "leaf.vive").rename(leaf / "leaf.vive")
    unit = '[[module]]\nname="leaf"\nsurface=["leaf.vive"]\n'
    (leaf / "vive.toml").write_text('[package]\nlanguage="1"\nname="leaf"\nversion="1"\n' + unit)
    subprocess.run([HERE.parents[3] / "vive", "package", "pack", leaf, "--cache", leaf / "cache",
                    "-o", project / "leaf.vpkg"], check=True, stdout=subprocess.DEVNULL)
    manifest.write_text(manifest.read_text().replace(unit, '[dependencies]\nleaf="leaf.vpkg"\n'))
    values = session([
        message("initialize", {"capabilities": {}}, 1), open_file("main"),
        ask(2, "hover", "main", 5, nested.rindex("x")),
        ask(3, "completion", "main", 5, nested.rindex("x")),
        ask(4, "definition", "main", 5, nested.rindex("x")),
        message("shutdown", id=5), message("exit"),
    ], "--project", project)
    assert values[2]["contents"]["value"] == "x: word" and values[4] is None, values
    assert [v["label"] for v in values[3]] == ["box.body.item.x"], values[3]

    # A packed qualifier has a name but no source site, even when the
    # caller also uses that name for a parameter.
    call = "pub fn read(l:&l.Row) -> word = l.x(l.x)?;"
    values = session([
        message("initialize", {"capabilities": {}}, 1),
        open_file("main", "module main; import leaf as l;\n" + call + "\n"),
        ask(2, "definition", "main", 1, call.index("l.x")),
        ask(3, "hover", "main", 1, call.rindex("x")),
        ask(4, "hover", "main", 1, call.index("l.x")),
        message("shutdown", id=5), message("exit"),
    ], "--project", project)
    assert values[2] is None and values[4]["contents"]["value"] == "module leaf", values
    assert values[3]["contents"]["value"] == "x: word", values

    # Lowering replaces the child inputs with one owner and two bounds each.
    manifest.write_text('[package]\nlanguage="1"\nname="cuts"\nversion="1"\nsources=["cuts.vive"]\n')
    public = "fn choose(edit left right:mutslice<word>) -> count:word = right.len"
    private = "private fn more(edit child:mutslice<word>, extra:word) -> count:word = extra +% child.len"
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
    source += "fn inline_copy(src:&Pair) -> result:word = joined(src.first, src.second)?\n"
    inline = len(source.splitlines())
    (project / "forward.vive").write_text(source)
    stream = [message("initialize", {"capabilities": {}}, 1), message("initialized", {}), open_file("forward")]
    for entry, line in [("copy", 13), ("relay", 15), ("inline_copy", inline)]:
        stream.append(message("vive/inspect", {
            "textDocument": {**doc("forward"), "version": 1}, "entry": entry, "position": at(line - 1, 2),
            "shorten": True,
        }, line))
    stream += [message("shutdown", id=2), message("exit")]
    proc = subprocess.run([SERVER, "--project", project], input=b"".join(stream), capture_output=True, check=True)
    values = {m["id"]: m["result"] for m in replies(BytesIO(proc.stdout)) if "id" in m}
    assert "shorter" not in values[13] and "shorter" not in values[inline]
    assert values[15]["shorter"]["trial"]["line"].strip() == "return joined(..)?"

    print("Mixed project LSP signatures, cross-file definitions and overlay diagnostics passed")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        main(Path(tmp).resolve() / "sample")
