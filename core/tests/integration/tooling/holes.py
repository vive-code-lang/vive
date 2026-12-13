# SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
"""Compare local suggestions with complete admission and real LSP overlays."""
from io import BytesIO
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lsp import SERVER, HERE, at, message, replies, utf16


def query(path, *context, reject=None, **fills):
    args = [arg for name, text in fills.items() for arg in ("--fill", name, text)]
    p = subprocess.run([SERVER, "--holes", path, *context, *args], capture_output=True, text=True)
    if reject is not None:
        assert p.returncode == 2 and reject in json.loads(p.stderr)["reason"], p
        return
    assert p.returncode == 0, p.stderr
    result = json.loads(p.stdout)
    assert result["admitted"] == (result["status"] == "complete") == (not result["holes"])
    return result["holes"]


def options(hole):
    return {x["text"]: x for x in hole["completions"]}


def split(path):
    draft = """fn pick(take item:owner, flag:word) -> accepted:owner ! refused:owner
  if flag
    fail move item
  return move item

fn use(take item:owner, flag:word) -> accepted:owner ! refused:owner
  if try invoke pick(item, flag, a, b)
    return ??yes
  else
    fail ??no
"""
    path.write_text(draft)
    yes, no = query(path)
    assert (yes["exit"], yes["owners"], list(options(yes))) == ("ok", ["a"], ["move a"])
    assert (no["exit"], no["owners"], list(options(no))) == ("err", ["b"], ["move b"])
    dest = next(s for s in no["slots"] if s["name"] == "refused")
    assert dest["requiredLive"] == dict(ok=False, err=True)
    assert dest["typePermissions"]["copy"] is None
    remaining, = query(path, yes="move a")
    assert remaining == no
    query(path, no="move a", reject="not definitely live")
    assert not query(path, yes="move a", no="move b")
    assert path.read_text() == draft
    cli = SERVER.with_name("vive")
    native = SERVER.with_name("nativeC")
    for cmd in ([cli, "check", path], [native, "export", path, "use", "example"]):
        p = subprocess.run(cmd, capture_output=True, text=True)
        assert p.returncode != 0 and "?" in p.stderr, p
    path.write_text(draft.replace("??yes", "move a").replace("??no", "move b"))
    subprocess.run([cli, "check", path], check=True, capture_output=True)


def calls(path):
    path.write_text("""record Pair value:word
fn read(box:ref<Pair>) -> output:ref<word>@box = &box.value
fn loan(x:ref<Pair>,y:ref<Pair>) -> result:ref<word>@x
  return ??ref
""")
    hole, = query(path)
    assert hole["expected"] == [dict(name="result", type="ref<word>", origins=["x"])]
    offered = options(hole)
    assert "&x.value" in offered and "&y.value" not in offered
    call = offered["read(x)?"]["call"]
    assert call["bindings"][-1]["origin"]["parents"] == ["x"]
    assert not query(path, ref="read(x)?")
    query(path, ref="&y.value", reject="must derive from 'x'")

    (path.parent / "pair.vive").write_text("private record Pair read value:i16 hidden:i16\n")
    path.write_text("""import pair.vive
fn borrow(src other:&i16) -> out:&i16@src = ??loan
fn scalar(src:&Pair, value:&i16): i16 = ??field
""")
    loan, field = query(path)
    assert "&src" in options(loan) and "&other" not in options(loan)
    assert {"src.value", "value"} <= options(field).keys() and "src.hidden" not in options(field)
    assert not query(path, loan="&src", field="src.value")
    assert not query(path, loan="&src", field="value")

    (path.parent / "pair.vive").write_text("""private record Pair<T> read key:T read data:slots<T> hidden:owner
record Row<T> item:Pair<T>
""")
    path.write_text("""import pair.vive
fn borrow<T>(a b:&Row<T>) -> key:&T@a = ??key
fn size<T>(src:&Row<T>) -> n:word = ??size
""")
    loan, size = query(path)
    assert "&a.item.key" in options(loan) and "&b.item.key" not in options(loan)
    assert {"src.item.data.capacity", "src.item.data.len"} <= options(size).keys()
    assert "src.item.hidden.len" not in options(size)
    assert not query(path, key="&a.item.key", size="src.item.data.capacity")

    path.write_text("""fn pass<T>(take x:T, flag:word) -> y:T ! x
  if flag fail x
  return move x
private choose(take x:owner, flag:word) -> y:owner ! x = ??send
""")
    hole, = query(path)
    text = "pass(move x, flag)?"
    call = options(hole)[text]["call"]
    assert call["types"] == ["owner"]
    assert call["bindings"][0]["err"] and not call["bindings"][0]["ok"]
    assert not query(path, send=text)

    path.write_text("frame module keys; private choose(value:word) -> result:word = ??item;")
    hole, = query(path)
    assert "value" in options(hole)
    assert not query(path, item="value")

    path.write_text("""fn duplicate<T>(x:T) -> y:T
  dup(y, x)
  return y
fn borrow(x:owner) -> y:owner = ??copy
fn use(x:word) -> y:word = ??use
""")
    copy, use = query(path)
    assert "duplicate(x)?" not in options(copy) and "duplicate(x)?" in options(use)
    query(path, copy="duplicate(x)?", reject="copying")

    generic = """method Choose<T>(value?:T) ok value err -
fn pick<T>(x:&T) -> n:word = ??choice
fn wrap<T>(x:&T) -> n:word = pick(x)?
"""
    path.write_text(generic)
    assert options(query(path)[0])["Choose()?"]["requirements"]
    assert not query(path, choice="Choose()?")
    path.write_text(generic + "fn use(x:&word) -> n:word = wrap(x)?\n")
    assert "Choose()?" not in options(query(path)[0])

    path.write_text("import channel\nproc choose in x:word @tx ok x @tx err x\n  ??keep\nend\n")
    hole, = query(path)
    assert hole["heldGrants"] == ["@tx"] and list(options(hole)) == ["return ok"]
    query(path, keep="return err", reject="grants")

    path.write_text("""places: word
arithmetic wrapping
signature Row data:bytes offset:word
fn size ..left:Row ..right:Row => left.data.len + right.offset
fn choose ..left:Row ..right:Row => ??n
""")
    hole, = query(path)
    offered = options(hole)
    assert {"left.data.len", "right.offset", "size(..)?"} <= offered.keys()
    assert not query(path, n="left.data.len")
    assert not query(path, n="size(..)?")

    path.write_text("""places: word
pub proc choose(?out, x) -> out
  step := fn(y) => ??n
  return step(x)?
""")
    hole, = query(path)
    assert "y" in options(hole)
    assert not query(path, n="y")

    queue = "private record Queue<T> size:word storage:buffer<T> derive zero\n"
    (path.parent / "queue.vive").write_text(queue)
    for decl in (queue, "import queue.vive\n"):
        path.write_text(decl + "fn empty() -> out:Queue<word> = ??make\n")
        hole, = query(path)
        assert "call" in options(hole)["..0"]
        for fill in options(hole):
            assert not query(path, make=fill)


def constructors(path):
    path.write_text("""variant Result<T> = Empty | Some payload:T lo hi:word
fn present<T>(take item:T, lo hi:word) -> out:Result<T> ! item = ??wrap
fn absent() -> out:Result<owner> = ??nothing
""")
    present, absent = query(path)
    assert list(options(present)) == ["Some(move item, ..)"]
    assert list(options(absent)) == ["Empty()"]
    assert not query(path, wrap="Some(move item, ..)", nothing="Empty()")

    path.write_text("""record Box data:owner count:word
fn take_data(take box:Box) -> out:owner ! box
  with move box as ..
    return ??take
""")
    opened, = query(path)
    assert opened["places"]["data"] == opened["places"]["box.data"]
    assert list(options(opened)) == ["move data"]
    assert not query(path, take="move data")
    path.write_text(path.read_text().replace("return ??take", "??take"))
    step, = query(path)
    assert list(options(step)) == ["return move data", "fail"]
    assert not query(path, take="fail")

    path.write_text("""record Box data:owner count:word
record Row box:Box id:word
fn count(edit row:Row) -> n:word
  with edit row
    with edit row.box
      return ??field
fn change(edit row:Row) -> n:word
  with edit row as ..
    box.count +%= 1
    return ??updated
""")
    nested, updated = query(path)
    assert "row.box.data" in nested["places"]
    assert {"row.box.count", "row.box.data.len"} <= options(nested).keys()
    assert {"box.count", "box.data.len"} <= options(updated).keys()
    assert not query(path, field="row.box.data.len", updated="box.count")

    path.write_text("""record Count value:word
record Box saved:Count next:word
record Row box:Box id:word
fn update(edit row:Row, x:word)
  with edit row
    row.box.next = ??value
""")
    field, = query(path)
    assert field["expected"] == [dict(name="row.box.next", type="word", origins=[])]
    assert "row.box.saved.value" in options(field)
    assert "move row.box.saved.value" not in options(field)
    assert not query(path, value="row.box.saved.value")

    pair = "private record Pair x y:i16\n"
    (path.parent / "pair.vive").write_text(pair)
    make = "fn make(x:&i16, y:i16) -> out:Pair = ??both\n"
    path.write_text(pair + make)
    hole, = query(path)
    assert ".(..)" in options(hole)
    assert not query(path, both=".(..)")
    path.write_text("import pair.vive\n" + make)
    hole, = query(path)
    assert not options(hole)

    wrapper = "private record Wrapped<T> item:T\n"
    take = "fn unwrap<T>(take box:Wrapped<T>) -> out:T ! box = ??item\n"
    path.write_text(wrapper + take + "fn read(box:Wrapped<word>) -> n:word = ??value\n")
    item, value = query(path)
    assert "move box.item" in options(item) and "move box.item" not in options(value)
    assert not query(path, item="move box.item", value="box.item")
    (path.parent / "wrapped.vive").write_text(wrapper)
    path.write_text("import wrapped.vive\n" + take)
    hidden, = query(path)
    assert not options(hidden)


def scoped_exits(path):
    path.write_text("""record Pair x y:word
fn first(edit p:Pair) -> n:word
  with edit p as ..
    return ??field
fn read(take a:owner, edit p:Pair) -> n:word ! a
  drop(a)
  return first(edit p)?
""")
    hole, = query(path)
    assert "x" in options(hole)
    assert not query(path, field="x")

    path.write_text("""record Box data:owner count:word
record Row box:Box
fn size(edit data:owner) -> n:word = data.len
fn read(edit row:Row) -> out:word
  n = size(edit row.box.data)?
  return ??answer
""")
    hole, = query(path)
    assert "n" in options(hole)
    assert not query(path, answer="n")

    path.write_text("""fn size(take x:owner) -> n:word
  using x
  using loan := &x
  return ??count
""")
    hole, = query(path)
    assert "x.len" in options(hole)
    assert not query(path, count="x.len")


def file_imports(work):
    work.mkdir()
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="math"\nversion="1"\nsources=["app.vive"]\n'
                                    '[features.more]\nsources=["extra.vive"]\n')
    (work / "extra.vive").write_text("fn inc(x:word) -> y:word = x +% 1\n")
    path = work / "app.vive"
    draft = "fn solve(x:word) -> y:word = ??answer\n"
    path.write_text(draft)
    context = ("--project", work, "--feature", "more")
    assert "inc(x)?" not in options(query(path, *context)[0])
    path.write_text("import extra.vive\n" + draft)
    assert "inc(x)?" in options(query(path, *context)[0])
    assert not query(path, *context, answer="inc(x)?")


def value_constructors(work):
    work.mkdir()
    (work / "types.vive").write_text("""module types;
pub domain N = 0..99;
pub record Pair { low high:N; }
pub sum Choice { Empty, Both(Pair) }
pub empty() -> Choice => Choice.Empty();
""")
    (work / "helper.vive").write_text("module helper; import types as t; pub read(c:t.Choice) -> word => 7;")
    path = work / "client.vive"
    path.write_text("""module client; import types as t; import types as data;
pub pair(low high:t.N) -> t.Pair => ??pair;
pub choose(p:t.Pair) -> t.Choice => ??choice;
pub result(n:t.N) -> Result[t.N,t.N] => ??result;
""")
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="pairs"\nversion="1"\n' + "".join(
        f'[[module]]\nname="{name}"\nsurface=["{name}.vive"]\n' for name in ("client", "helper", "types")))
    for context in ((), ("--project", work)):
        pair, choice, result = query(path, *context)
        assert "t.Pair(low, high)" in options(pair)
        assert {"t.Choice.Empty()", "t.Choice.Both(p)", "t.empty()"} <= options(choice).keys()
        assert result["expected"][0]["type"] == "Result[t.N,t.N]"
        assert {"Ok(n)", "Err(n)"} <= options(result).keys()
        assert not query(path, *context, pair="t.Pair(low, high)", choice="t.Choice.Both(p)", result="Err(n)")
    path.write_text("module client; import helper as h; pub use() -> word => h.read(??choice);")
    choice, = query(path, "--project", work)
    assert choice["expected"][0]["type"] == "pairs.types.Choice"
    assert not options(choice)


def large_draft(path):
    # A late marker used to overflow the stack while scanning ordinary tokens.
    helpers = "".join(f"fn f{i}(x:word) -> y:word = x\n" for i in range(1024))
    path.write_text(helpers + "fn last(x:word) -> y:word = ??pick\n")
    assert not query(path, pick="x")


def local_places(path):
    path.write_text("""places: word
fn score(n) => ??body
fn delta(x:i16, flag:word): i16
  if flag
    x:i16 := ??seed
    return x
  return x
""")
    body, seed = query(path)
    assert body["exit"] == "ok" and set(options(body)) == {"0", "1", "n"}
    assert seed["expected"] == [dict(name="x", type="i16", origins=[])] and "x" in options(seed)
    assert not query(path, body="n", seed="x")

    path.write_text("module scores; pub fn score(n:word) -> word => ??body;")
    braced, = query(path)
    assert "n" in options(braced) and not query(path, body="n")

    path.write_text("""fn test(flag:word,x:word) -> y:word
  if flag
    let x:bool = ??shadow
    return ??one
  else
    let w = 2
    ??two
""")
    shadow, one, two = query(path)
    assert set(options(shadow)) == {"true", "false"}
    assert not one["reachable"] and "return w" in options(two)
    one, two = query(path, shadow="true")
    assert one["reachable"] and "x" not in options(one)
    assert "return x" in options(two)
    assert not query(path, shadow="true", one="flag", two="return w")


def scalar(path):
    path.write_text("variant State = Done | Active\n"
                    "fn size(input:bytes, bag:&buffer<u8>, state:&State): word = ??value\n")
    value, = query(path)
    assert {"input.len", "input.stride", "bag.capacity", "state.tag"} <= options(value).keys()
    assert "input.capacity" not in options(value)
    assert not query(path, value="bag.capacity")

    path.write_text("fn offset(): range<-9,-2,i8> = ??shift\nfn zero(): f32 = ??amount\n")
    offset, zero = query(path)
    assert "-2" in options(offset) and "0.0" in options(zero)
    assert not query(path, shift="-2", amount="0.0")

    path.write_text("fn pair() -> left right:u8 = ??pair\n"
                    "fn mixed() -> ok:bool delta:range<1,7,u8> = ??mixed\n")
    pair, mixed = query(path)
    assert "..0" in options(pair) and "false, 1" in options(mixed)
    assert not query(path, pair="..0", mixed="false, 1")

    (path.parent / "helper.vive").write_text(
        "module helper; pub domain N = 1..255;\n"
        "aside(x:N) -> N { return x; } pub step(x:N) -> N { return aside(x); }")
    path.write_text("module entry; import helper; pub go(x:helper.N) -> helper.N { return ??value; }")
    value, = query(path)
    assert value["expected"] == [dict(type="helper.N", bounds=[1, 255])]
    assert set(options(value)) == {"x", "1", "helper.step(x)"}
    query(path, value="false", reject="Bool")
    assert not query(path, value="helper.step(x)")


def family(path):
    path.write_text("""fn single(value:f32) -> n:word = 1
fn both<T>(value:T) -> n:word = 0
static for F in [f32, f64]
  fn choose_{F}(value:F) -> n:word
    return ??pick
""")
    a, b = query(path)
    assert "single(value)?" not in options(a)
    assert options(a).keys() == options(b).keys()
    assert [options(h)["both(value)?"]["call"]["types"] for h in (a, b)] == [["f32"], ["f64"]]
    assert not query(path, pick="both(value)?")


def session(doc, draft, requests, *args):
    data = [
        message("initialize", {"capabilities": {}}, 1), message("initialized", {}),
        message("textDocument/didOpen", dict(textDocument=dict(**doc, text=draft, languageId="vive"))),
        *requests, message("shutdown", id=len(requests) + 2), message("exit"),
    ]
    p = subprocess.run([SERVER, *args], input=b"".join(data), capture_output=True, check=True)
    return {r["id"]: r for r in replies(BytesIO(p.stdout)) if "id" in r}


def cursor_completion(path):
    draft = """fn ready(x:word) -> y:word = x
fn waiting(x:word) -> y:word = ??later
fn blocked(x:word) -> y:word = waiting(x)?
fn choose(x:word) -> y:word = ??here
"""
    doc = dict(uri=path.as_uri(), version=1)
    line = draft.splitlines()[3]
    span = dict(start=at(3, line.index("??")), end=at(3, len(line)))
    ask = message("textDocument/completion", dict(textDocument=doc, position=span["end"]), 2)
    choices = session(doc, draft, [ask])[2]["result"]
    assert all(c["textEdit"]["range"] == span and c["filterText"] == "??here" for c in choices)
    ranked = sorted(choices, key=lambda c: c["sortText"])
    assert [c["label"] for c in ranked] == ["x", "0", "1", "ready(x)?"]


def provider(work):
    library = work / "library.vive"
    library.write_text("import leaf.vive\n")
    leaf = dict(uri=(work / "leaf.vive").as_uri(), version=1, languageId="vive",
                text="fn read(n:word) -> out:word = n\n")
    doc = dict(uri=(work / "client.vive").as_uri(), version=1)
    draft = "module client; domain N=0..0; read(n:N)->Result[N,N]; pub run(n:N)->Result[N,N] => read(??arg);"
    pos = at(0, draft.index("??arg"))
    results = session(doc, draft, [
        message("textDocument/didOpen", dict(textDocument=leaf)),
        message("textDocument/completion", dict(textDocument=doc, position=pos), 2),
        message("vive/holes", dict(textDocument=doc, fills={"arg": "n"}), 3),
    ], "--core-library", library)
    assert any(choice["label"] == "n" for choice in results[2]["result"])
    assert results[3]["result"]["admitted"]


def project(work):
    shutil.copytree(HERE.parent / "packages/mixed", work)
    path = work / "policy.vive"
    original = path.read_text()
    doc = dict(uri=path.as_uri(), version=1)
    draft = """module packet;
implements valid(input, index) {
    match read(input, index) {
        Found(value) => { /* 🍋 ??ignored */ return ??yes; }
        Short => { return ??no; }
    }
}
"""
    def ask(id, **fills):
        return message("vive/holes", dict(textDocument=doc, fills=fills), id)

    pos = at(3, utf16(draft.splitlines()[3].split("??yes")[0]))
    results = session(doc, draft, [
        ask(2), ask(3, yes="value != 0"), ask(4, yes="value != 0", no="false"),
        message("textDocument/completion", dict(textDocument=doc, position=pos), 5),
        message("vive/holes", dict(textDocument={**doc, "version": 0}), 6),
    ], "--project", work)
    yes, no = results[2]["result"]["holes"]
    assert yes["visible"]["value"] == "packet.Word" and "value" not in no["visible"]
    assert yes["range"]["start"] == pos
    assert not results[3]["result"]["admitted"] and results[4]["result"]["admitted"]
    assert len(results[4]["result"]["edits"]) == 2
    assert any(x["textEdit"] == dict(range=yes["range"], newText="true") for x in results[5]["result"])
    assert "source version" in results[6]["error"]["message"]
    assert path.read_text() == original


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        path = root / "entry.vive"
        split(path)
        calls(path)
        constructors(path)
        value_constructors(root / "choices")
        file_imports(root / "helpers")
        scoped_exits(path)
        large_draft(path)
        local_places(path)
        scalar(path)
        family(path)
        cursor_completion(path)
        provider(root)
        project(root / "packet")
    print("Hole completions, split duties, loan origins, grants, executable rejection and package overlays passed")
