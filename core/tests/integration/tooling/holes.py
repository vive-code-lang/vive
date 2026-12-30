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
  if flag != 0
    fail move item
  return move item

pub fn use(take item:owner, flag:word) -> accepted:owner ! refused:owner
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
fn read(box:ref<Pair>) -> output:ref<word>@box => &box.value
fn loan(x:ref<Pair>,y:ref<Pair>) -> result:ref<word>@x
  return ??ref
""")
    hole, = query(path)
    assert hole["expected"] == [dict(name="result", type="ref<word>", origins=["x"])]
    offered = options(hole)
    assert "&x.value" in offered and "&y.value" not in offered
    call = offered["read(x)"]["call"]
    assert call["bindings"][-1]["origin"]["parents"] == ["x"]
    assert not query(path, ref="read(x)")
    query(path, ref="&y.value", reject="must derive from 'x'")

    (path.parent / "pair.vive").write_text("pub opaque record Pair read value:i16 hidden:i16\n")
    path.write_text("""import pair (Pair)
fn borrow(src other:&i16) -> out:&i16@src => ??loan
fn scalar(src:&Pair, value:&i16): i16 => ??field
""")
    loan, field = query(path)
    assert "&src" in options(loan) and "&other" not in options(loan)
    assert {"src.value", "value"} <= options(field).keys() and "src.hidden" not in options(field)
    assert not query(path, loan="&src", field="src.value")
    assert not query(path, loan="&src", field="value")

    (path.parent / "pair.vive").write_text("""pub opaque record Pair<T> read key:T read data:slots<T> hidden:owner
pub record Row<T> item:Pair<T>
""")
    path.write_text("""import pair (Row)
fn borrow<T>(a b:&Row<T>) -> key:&T@a => ??key
fn size<T>(src:&Row<T>) -> n:word => ??size
""")
    loan, size = query(path)
    assert "&a.item.key" in options(loan) and "&b.item.key" not in options(loan)
    assert {"src.item.data.capacity", "src.item.data.len"} <= options(size).keys()
    assert "src.item.hidden.len" not in options(size)
    assert not query(path, key="&a.item.key", size="src.item.data.capacity")

    path.write_text("""fn pass<T>(take x:T, flag:word) -> y:T ! x
  if flag != 0 fail x
  return move x
fn choose(take x:owner, flag:word) -> y:owner ! x => ??send
""")
    hole, = query(path)
    text = "pass(move x, flag)"
    call = options(hole)[text]["call"]
    assert call["types"] == ["owner"]
    assert call["bindings"][0]["err"] and not call["bindings"][0]["ok"]
    assert not query(path, send=text)

    path.write_text("fn choose(value:word) -> result:word => ??item")
    hole, = query(path)
    assert hole["expected"][0]["name"] == "result"
    assert "value" in options(hole)
    assert not query(path, item="value")

    path.write_text("fn id(v:word):word => v\nfn choose(result:word):word => ??item\n")
    hole, = query(path)
    assert hole["expected"][0]["name"] == ""
    by_slot = {s["name"]: s["sourceName"] for s in hole["slots"]}
    text = "id(result)"
    read, write = options(hole)[text]["call"]["bindings"]
    assert by_slot[read["actual"]] == "result"
    assert write["formal"] == by_slot[write["actual"]] == ""
    assert not query(path, item=text)

    path.write_text("""fn duplicate<T>(x:T) -> y:T
  dup(y, x)
  return y
fn borrow(x:owner) -> y:owner => ??copy
fn use(x:word) -> y:word => ??use
""")
    copy, use = query(path)
    assert "duplicate(x)" not in options(copy) and "duplicate(x)" in options(use)
    query(path, copy="duplicate(x)", reject="copying")

    path.write_text(path.read_text() + """fn fresh(src:owner) -> y:owner => owner.new(src.len)
bind duplicate<owner> fresh
method make<T>(item:T, out?:T) ok = out err =
bind make<owner> fresh
""")
    offered = options(query(path)[0])
    assert offered["duplicate(x)"]["call"] == offered["fresh(x)"]["call"]
    assert "make(x)" not in offered
    query(path, copy="make(x)", reject="copying")
    path.write_text(path.read_text().replace("make<T>(item:", "make<T>(read item:"))
    offered = options(query(path)[0])
    assert offered["make(x)"]["call"] == offered["fresh(x)"]["call"]

    path.write_text(path.read_text() + """record Policy
fn relay<T>(p:Policy, src:T) -> out:T => duplicate(src)
method via<P,T>(read p:P, read src:T, out?:T) ok = out err =
bind via<Policy,_> relay
fn ask(p:Policy, src:owner) -> out:owner => ??send
""")
    text = "via(p, src)"
    call = options(query(path)[-1])[text]["call"]
    assert call["procedure"] == "via" and call["implementation"] == dict(procedure="relay", types=["owner"])
    assert not query(path, copy="make(x)", use="duplicate(x)", send=text)
    path.write_text(path.read_text().replace("bind duplicate<owner> fresh", ""))
    assert text not in options(query(path)[-1])
    query(path, send=text, reject="copying")

    pair = """record Pair<A,B> left:A right:B
fn peek<A,B>(x:Pair<A,B>) -> n:word
  item := &x.left
  return 3
method apply<T>(read value:T,n?:word) ok = n err =
fn ask<U>(x:Pair<word,destinations<word>>) -> n:word => ??choice
"""
    path.write_text(pair)
    offered = options(query(path)[0])
    for text in ("peek(x)", "apply(x)"):
        assert text in offered
        assert not query(path, choice=text)
    path.write_text(pair.replace("&x.left", "&x.right"))
    assert "peek(x)" not in options(query(path)[0])
    query(path, choice="peek(x)", reject="Declare 'edit x'")

    method = """fn selected(edit x:word) -> result:word
  result = x +% 1
method pick<T>(x:T result?:word) ok = result err =
bind pick<word> selected
pub fn use(x:word) -> result:word => ??choice
"""
    path.write_text(method)
    call = options(query(path)[0])["pick(x)"]["call"]
    assert [b["scalarReadOnly"] for b in call["bindings"]] == [True, None]
    assert not query(path, choice="pick(x)")
    writer = method.replace("  result =", "  x += 1\n  result =")
    for formal in ("x:T", "edit x:T"):
        path.write_text(writer.replace("x:T", formal))
        call = options(query(path)[0])["pick(x)"]["call"]
        assert [b["scalarReadOnly"] for b in call["bindings"]] == [False, None]
        assert not query(path, choice="pick(x)")
        query(path, choice="pick(edit x)", reject="read-only")

    physical = """proc store<T>(x:T, result?:word) ok = result err =
  locals saved:T
  move x saved
  move saved x
  set result 9
  return ok
end
pub fn use<U>(n:U) -> result:word => ??choice
"""
    path.write_text(physical)
    assert "store(n)" in options(query(path)[0])
    assert not query(path, choice="store(n)")
    path.write_text(physical.replace("<U>", "<U:integer>").replace("(x:T", "(edit x:T"))
    assert "store(n)" in options(query(path)[0])
    assert not query(path, choice="store(n)")

    generic = """method Choose<T>(value?:T) ok value err -
fn pick<T>(x:&T) -> n:word => ??choice
fn wrap<T>(x:&T) -> n:word => pick(x)
"""
    path.write_text(generic)
    assert options(query(path)[0])["Choose()"]["requirements"]
    assert not query(path, choice="Choose()")
    path.write_text(generic + "fn use(x:&word) -> n:word => wrap(x)\n")
    assert "Choose()" not in options(query(path)[0])

    for body, yes, no in [
        ("pub proc choose in x:word @tx ok x @tx err x\n  ??keep\nend\n", "return ok", "return err"),
        ("pub proc choose(x:word, @tx) ok(x, @tx) err(x)\n  ??keep\n", "return", "fail"),
    ]:
        path.write_text("import std.channel\n" + body)
        hole, = query(path)
        assert hole["heldGrants"] == ["@tx"] and list(options(hole)) == [yes]
        assert not query(path, keep=yes)
        query(path, keep=no, reject="grants")

    path.write_text("pub fn choose(x:word):word = core(out)\n  ??keep\nend\n")
    assert list(options(query(path)[0])) == ["return err"]
    path.write_text("pub fn choose(take x:word):word = core(out)\n  set out x\n  ??keep\nend\n")
    assert not options(query(path)[0])
    assert not query(path, keep="clear x\n  return ok")

    path.write_text("""places: word
arithmetic wrapping
signature Row data:bytes offset:word
fn size ..left:Row ..right:Row => left.data.len + right.offset
fn choose ..left:Row ..right:Row => ??n
""")
    hole, = query(path)
    offered = options(hole)
    assert {"left.data.len", "right.offset", "size(..)"} <= offered.keys()
    assert not query(path, n="left.data.len")
    assert not query(path, n="size(..)")

    path.write_text("""places: word
pub proc choose(out?, x) -> out
  step := fn(y) => ??n
  return step(x)
""")
    hole, = query(path)
    assert "y" in options(hole)
    assert not query(path, n="y")

    queue = "pub opaque record Queue<T> size:word storage:buffer<T> derive zero\n"
    (path.parent / "queue.vive").write_text(queue)
    for decl in (queue, "import queue (Queue)\n"):
        path.write_text(decl + "fn empty() -> out:Queue<word> => ??make\n")
        hole, = query(path)
        assert "call" in options(hole)["..0"]
        for fill in options(hole):
            assert not query(path, make=fill)


def repeated_operands(path):
    draft = """fn peek<T>(n:&T):word => 1
fn pair<T>(p:&T,n:T):word => 1
fn ask(n:word):word => ??answer
"""
    path.write_text(draft)
    assert "pair(&n, n)" in options(query(path)[0])
    assert not query(path, answer="pair(&n, n)")
    path.write_text(draft.replace("ask(n:word)", "ask(n:array<word,2>)"))
    choices = options(query(path)[0])
    assert "peek(&n)" in choices and "pair(&n, n)" not in choices
    assert not query(path, answer="peek(&n)")
    path.write_text("record Pool p:destinations<word>\n" + draft.replace("ask(n:word)", "ask<T>(n:T)")
                    + "fn relay(pool:Pool):word => ask(pool)\n")
    assert "peek(&n)" not in options(query(path)[0])

    path.write_text("""fn right(x y:&word) -> n:&word@y => &y
fn ask(take spare:word,x:&word) -> n:&word@x => ??answer
""")
    assert "right(x, x)" in options(query(path)[0])
    assert not query(path, answer="right(x, x)")

    path.write_text("""proc mark(read a:bytes,read b:bytes,n?:word) ok = n err =
  save b 7
  set n 1
  return ok
end
fn see(a b:bytes) -> n:word => 3
fn ask(x:bytes) -> n:word => ??answer
""")
    choices = options(query(path)[0])
    assert "see(x, x)" in choices and "mark(x, x)" not in choices
    query(path, answer="mark(x, x)", reject="shares its auxiliary bank")

    pair = """fn combine<U>(a b:U) -> n:word => 7
fn twice<T>(x:T) -> n:word => ??answer
"""
    path.write_text(pair)
    choice = options(query(path)[0])["combine(x, x)"]
    assert {u["kind"] for u in choice["requirements"]} == {"copy", "forget"}
    assert not query(path, answer="combine(x, x)")
    path.write_text(pair + "fn use(x:owner) -> n:word => twice(x)\n")
    assert "combine(x, x)" not in options(query(path)[0])
    query(path, answer="combine(x, x)", reject="'owner'")

    path.write_text("""fn before<T:integer>(a b:T,take c:T) -> n:word => 1
fn after<T:integer>(a:T,take b:T,c:T) -> n:word => 1
fn ask<T:integer>(take x:T) -> n:word => ??answer
""")
    choices = options(query(path)[0])
    for text in ("before(x, x, move x)", "after(x, move x, x)"):
        assert text in choices
        assert not query(path, answer=text)

    dispatch = """method act<T>(read p:&T,edit a:word,edit b:word,n?:word) ok = n err =
fn read(p:&word,edit a b:word) -> n:word => a
fn write(p:&bool,edit a b:word) -> n:word
  a = b
  return a
bind act<word> read
bind act<bool> write
fn via<T>(p:&T,edit a b:word) -> n:word => act(p,edit a,edit b)
fn ask(p:&word,edit x:word) -> n:word => ??answer
"""
    path.write_text(dispatch)
    repeated = "via(p, edit x, edit x)"
    assert repeated in options(query(path)[0])
    assert not query(path, answer=repeated)
    path.write_text(dispatch.replace("ask(p:&word", "ask(p:&bool"))
    choices = options(query(path)[0])
    assert repeated not in choices and "act(p, x, x)" in choices
    query(path, answer=repeated, reject="verified read-only scalar")
    assert not query(path, answer="act(p, x, x)")


def caller_policies(path):
    common = """proc danger(n?:word) ok = n err =
  fault
end
method score<T>(read x:&T,n?:word) ok = n err =
fn zero(x:&word) -> n:word => 0
fn boom(x:&bool) -> n:word => danger()
bind score<word> zero
bind score<bool> boom
fn pick<T>(x:&T) -> n:word => ??value
fn via<U>(x:&U) -> n:word => pick(x)
fn other(a:&bool) -> n:word => via(a)
"""
    workers = common + """pub fn pair(a b:&word) -> n:word !{spawn}
  invoke parallel via(a,l) | via(b,r) ?
  n = l +% r
"""
    path.write_text(workers)
    assert "score(x)" in options(query(path)[0])
    assert not query(path, value="score(x)")
    path.write_text(workers.replace("a b:&word", "a b:&bool"))
    assert "score(x)" not in options(query(path)[0])
    query(path, value="score(x)", reject="parallel worker")

    path.write_text("resource Ticket id:word\n" + common +
                    "pub fn hold(t:Ticket,a:&bool) -> n:word => via(a)\n")
    assert "score(x)" not in options(query(path)[0])
    query(path, value="score(x)", reject="'Ticket' has no implicit disposer")
    path.write_text("import std.channel\n" + common + """pub proc run(a:&word, n?:word, @tx) ok(a,n,@tx) err(a,@tx)
  n = via(a)
  return
""")
    assert "score(x)" not in options(query(path)[0])
    query(path, value="score(x)", reject="declared protocol state")

    path.write_text("""extern c threadsafe fn grip(id:word) -> n:word = lock_it effect lock.acquire@id
fn alt(key:word) -> n:word => grip(key)
fn pick(id key:word) -> n:word => ??value
fn via(id key:word) -> n:word => pick(key,id)
pub fn run(x y:word) -> n:word
  permit[lock.acquire@x] invoke via(x,y,n)?
""")
    choices = options(query(path)[0])
    assert "alt(key)" in choices and "grip(id)" not in choices
    assert not query(path, value="alt(key)")
    query(path, value="grip(id)", reject="outside the permitted resources")

    cycle = """loop(id,key)
fn loop(id key:word) -> n:word
  if id == 0
    return pick(key,id)
  return loop(id,key)"""
    path.write_text(path.read_text().replace("pick(key,id)", cycle))
    assert "alt(key)" not in options(query(path)[0])
    query(path, value="alt(key)", reject="recursive effects")

    lock = """extern c threadsafe fn grip(id:word) -> n:word = lock_it effect lock.acquire@id
extern c threadsafe fn release(id:word) = unlock_it effect lock.release@id
fn run [deadlock_free](id:word) -> n:word"""
    path.write_text(lock + " => ??value\n")
    assert "grip(id)" not in options(query(path)[0])
    path.write_text(lock + """
  receipt:word := ??value
  invoke release(id) either
  return receipt
""")
    assert "grip(id)" in options(query(path)[0])
    assert not query(path, value="grip(id)")


def selected_workers(path):
    callers = """record Policy
fn duplicate<T>(x:T) -> y:T
  dup(y, x)
  return y
fn fresh(src:owner) -> y:owner => owner.new(src.len)
bind duplicate<owner> fresh
fn relay<V>(p:Policy,x:V) -> out:V => ??body
method via<P,T>(read p:P, read x:T,out?:T) ok = out err =
bind via<Policy,_> relay
fn forward<R,U>(p:R,x:U) -> out:U => via(p,x)
fn outer<R,U>(p:R,x:U) -> out:U => forward(p,x)
pub fn ask(p:Policy,x:owner) -> out:owner => outer(p,x)
"""
    path.write_text(callers)
    offered = options(query(path)[0])
    assert "duplicate(x)" in offered and "forward(p, x)" not in offered
    assert not query(path, body="duplicate(x)")
    indirect = callers.replace("??body", "duplicate(x)").replace("=> forward(p,x)", "=> ??body")
    for draft, text in ((callers, "duplicate(x)"), (indirect, "forward(p, x)")):
        path.write_text(draft.replace("bind duplicate<owner> fresh", ""))
        assert text not in options(query(path)[0])
        query(path, body=text, reject="copying")
    path.write_text("""fn choose<T>(x:T) -> n:word => 0
fn fresh(x:owner) -> n:word => ??selected
bind choose<owner> fresh
fn helper<U>(x:U) -> n:word => choose(x)
fn read_word(x:word) -> n:word => ??known
""")
    selected, known = query(path)
    assert not {"choose(x)", "helper(x)"}.intersection(options(selected))
    assert "choose(x)" in options(known)
    assert not query(path, selected="x.len", known="choose(x)")
    path.write_text(path.read_text().replace("=> choose(x)", "=> ??generic"))
    assert "choose(x)" not in options(query(path)[1])
    assert "choose(x)" in options(query(path, selected="x.len")[0])
    path.write_text(path.read_text().replace("helper<U>", "helper<U:integer>"))
    assert "choose(x)" in options(query(path)[1])

    recursive = """record Plain derive copy forget
method pick<R,A,B>(out?:word) ok = out err =
fn exact():word => 7
fn literal<X:integer,Y>():word
  value:X := 256
  return value.bits
bind pick<Plain,word,u8> exact
bind pick<Plain,_,_> literal
fn rotate<R,A,B>(p:R,a:A,b:B,n:word):word
  if n == 0 return pick<R,A,B>()
  return rotate(p,b,a,n -% 1)
pub fn ask(p:Plain,a:word,b:u8,n:word):word => ??choice
"""
    call = "rotate(p, a, b, n)"
    path.write_text(recursive)
    assert call not in options(query(path)[0])
    query(path, choice=call, reject="256")
    for valid in (recursive.replace("256", "255"), recursive + "bind pick<Plain,u8,word> exact\n"):
        path.write_text(valid)
        assert call in options(query(path)[0])
        assert not query(path, choice=call)

    mandatory = """resource Ticket id:word
method work<T>(read x:T,n?:word) ok = n err =
fn quiet(x:word) -> n:word => 7
proc danger(read x:owner,n?:word) ok = n err =
  fault
end
bind work<word> quiet
bind work<owner> danger
fn run<T>(x:T) -> n:word => work(x)
pub fn ask(t:Ticket,x:word) -> n:word => ??answer
"""
    path.write_text(mandatory)
    assert "run(x)" in options(query(path)[0])
    assert not query(path, answer="run(x)")
    path.write_text(mandatory.replace("t:Ticket,x:word", "t:Ticket,x:owner"))
    assert "run(x)" not in options(query(path)[0])
    query(path, answer="run(x)", reject="'Ticket' has no implicit disposer")

    grant = """record Policy
fn lend<T>(p:Policy,x:T) -> n:word
  v := &x
  return 3
method inspect<P,T>(read p:P,read x:T,n?:word) ok = n err =
bind inspect<Policy,_> lend
fn choose<R,U>(p:R,x:U) -> n:word => ??slot
pub fn test(p:Policy,x:destinations<word>) -> n:word => choose(p,x)
"""
    for draft in (grant, grant.replace("<R,U>(p:R,x:U)", "<R>(p:R,x:destinations<word>)")):
        path.write_text(draft)
        assert "inspect(p, x)" not in options(query(path)[0])
        query(path, slot="inspect(p, x)", reject="Declare 'edit x'")


def constructors(path):
    path.write_text("""variant Result<T> = Empty | Some payload:T lo hi:word
fn present<T>(take item:T, lo hi:word) -> out:Result<T> ! item => ??wrap
fn absent() -> out:Result<owner> => ??nothing
""")
    present, absent = query(path)
    assert list(options(present)) == [".Some(move item, ..)"]
    assert list(options(absent)) == [".Empty()"]
    assert not query(path, wrap=".Some(move item, ..)", nothing=".Empty()")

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

    pair = "pub opaque record Pair x y:i16\n"
    (path.parent / "pair.vive").write_text(pair)
    make = "fn make(x:&i16, y:i16) -> out:Pair => ??both\n"
    path.write_text(pair + make)
    hole, = query(path)
    assert ".(..)" in options(hole)
    assert not query(path, both=".(..)")
    path.write_text("import pair (Pair)\n" + make)
    hole, = query(path)
    assert not options(hole)

    wrapper = "pub opaque record Wrapped<T> item:T\n"
    take = "fn unwrap<T>(take box:Wrapped<T>) -> out:T ! box => ??item\n"
    path.write_text(wrapper + take + "fn read(box:Wrapped<word>) -> n:word => ??value\n")
    item, value = query(path)
    assert "move box.item" in options(item) and "move box.item" not in options(value)
    assert not query(path, item="move box.item", value="box.item")
    (path.parent / "wrapped.vive").write_text(wrapper)
    path.write_text("import wrapped (Wrapped)\n" + take)
    hidden, = query(path)
    assert not options(hidden)


def quoted_places(path):
    path.write_text("""record Box `a-b`:word derive copy forget
proc leaf(n?:word) ok = n err =
  set n 1
  return ok
end
fn `ask-box`(edit box:Box, n:word):word
  `saved-id`:word := ??seed
  box.`a-b` = ??answer
  return `saved-id`
""")
    seed, _ = query(path)
    assert "n" in options(seed)
    answer, = query(path, seed="n")
    assert "`saved-id`" in options(answer)
    assert not query(path, seed="n", answer="`saved-id`")

    path.write_text("""record Box `a-b`:word derive copy forget
variant Choice = `some-id` n:word | true | clz n:word derive copy forget
fn `copy-id`(n:word):word => n
pub fn run(`my-id`:word):word => ??read
fn box(`my-id`:word):Box => ??wrap
fn reveal(`true`:Box):word => ??field
fn choice(x:word):Choice => ??tag
""")
    read, wrap, field, tag = query(path)
    assert "`my-id`" in options(read)
    fills = dict(read="`copy-id`(`my-id`)", wrap=".(`my-id`)", field="`true`.`a-b`", tag=".`some-id`(x)")
    for explicit in (".`true`()", ".clz(x)"):
        assert explicit in options(tag)
        assert not query(path, **dict(fills, tag=explicit))
    for hole in (read, wrap, field, tag):
        assert fills[hole["name"]] in options(hole)
    assert not query(path, **fills)

    path.write_text("""variant Pick = Value n:word derive copy forget
fn Value(amount:word):Pick => Pick.Value(amount +% 1)
fn clz(amount:word):word => amount +% 2
pub fn step(x:word):word
  a:Pick := ??tag
  b:word := ??n
  match a
    Value(v) => return v +% b
""")
    tag, _ = query(path)
    assert ".Value(x)" in options(tag)
    assert not query(path, tag=".Value(x)", n="x")
    picked = next(s["text"] for s in tag["completions"] if "call" in s)
    number, = query(path, tag=picked)
    counted = next(s["text"] for s in number["completions"] if "call" in s)
    path.write_text(path.read_text().replace("??tag", picked).replace("??n", counted))
    result = subprocess.check_output([SERVER.with_name("vive"), "run", path, "step", "17"])
    assert json.loads(result)["result"] == 37

    path.write_text("""fn add(`else` n:word):word => `else` + n
pub fn run(`else` n:word):word => ??result
""")
    hole, = query(path)
    chosen = options(hole)["add(`else`, n)"]
    assert chosen["call"]["bindings"][0]["formal"] == "else"
    assert not query(path, result=chosen["text"])


def task_observations(path):
    path.write_text("""mobile resource Handle serial:word
fn issue(n:word):Handle => Handle(n)
fn pair(n:word) -> high low:word
  return n,n
pub fn retain(ticket:word):Handle !{spawn}
  scope
    ticket := spawn issue(ticket)
    ??send
pub fn choose(n:word) -> head tail:word !{spawn}
  scope
    first := spawn pair(n)
    `if` := spawn pair(n)
    ??settle
    return ??answer
""")
    send, settle, answer = query(path)
    slot = next(s for s in send["slots"] if s["name"] == send["places"]["ticket"])
    assert slot["sourceName"] == "await ticket"
    assert "return await ticket" in options(send) and "await ticket" not in options(send)
    assert "await first" in options(settle) and "return await first" not in options(settle)
    assert not answer["reachable"]
    fills = dict(send="return await ticket", settle="await first")
    answer, = query(path, **fills)
    assert "await `if`" in options(answer) and "await first" not in options(answer)
    assert not query(path, **fills, answer="await `if`")


def scoped_exits(path):
    path.write_text("""pub fn early(n:word):word
  if n != 0 then return ??value
  return 0
""")
    hole, = query(path)
    assert "n" in options(hole)
    assert not query(path, value="n")

    path.write_text("""record Pair x y:word
fn first(edit p:Pair) -> n:word
  with edit p as ..
    return ??field
fn read(take a:owner, edit p:Pair) -> n:word ! a
  drop(a)
  return first(edit p)
""")
    hole, = query(path)
    assert "x" in options(hole)
    assert not query(path, field="x")

    path.write_text("""record Box data:owner count:word
record Row box:Box
fn size(edit data:owner) -> n:word => data.len
fn read(edit row:Row) -> out:word
  n := size(edit row.box.data)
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
    (work / "extra.vive").write_text("pub fn inc(x:word) -> y:word => x +% 1\n"
                                     "fn step open in app.vive (x:word):word => x +% 2\n")
    path = work / "app.vive"
    draft = "fn solve(x:word) -> y:word => ??answer\n"
    path.write_text(draft)
    context = ("--project", work, "--feature", "more")
    assert "inc(x)" not in options(query(path, "--project", work)[0])
    path.write_text("import extra (inc as z)\n" + draft)
    for args in ((), context):
        assert {"z(x)", "step(x)"} <= options(query(path, *args)[0]).keys()
        assert not query(path, *args, answer="z(x)")

    (work / "extra.vive").write_text("""pub record Policy<T> code:word derive copy forget
pub interface Lookup<Tag>
  fn get(self:&Self) -> n:word
pub fn worker<T>(p:&Policy<T>) -> n:word => 9
impl<T> Lookup<T> for Policy<T>
  get = worker
""")
    for selection, text in (("Lookup as View", "View.get(p)"), ("Lookup_get as Plain_get", "Plain_get(p)")):
        path.write_text(f"import extra (Policy, {selection})\nfn solve(p:&Policy<owner>):word => ??answer\n")
        for args in ((), context):
            assert text in options(query(path, *args)[0])
            assert not query(path, *args, answer=text)


def value_constructors(work):
    work.mkdir()
    (work / "types.vive").write_text("""pub domain N = 0..=99
pub record Pair low high:N derive copy forget
pub variant Choice = Empty | Both value:Pair derive copy forget
pub fn empty():Choice => Choice.Empty()
""")
    (work / "helper.vive").write_text("""import types as t
pub fn first():t.Choice => t.empty()
pub fn read(c:t.Choice):word => 7
""")
    path = work / "client.vive"
    path.write_text("""import types as t
import types as data
import std.result (Result)
pub fn pair(low high:t.N):t.Pair => ??pair
pub fn choose(p:t.Pair):t.Choice => ??choice
pub fn result(n:t.N):Result<t.N,t.N> => ??result
""")
    (work / "vive.toml").write_text('[package]\nlanguage="1"\nname="pairs"\nversion="1"\n[dependencies]\nstd={modules=["result"]}\n' + "".join(
        f'[[module]]\nname="{name}"\nsources=["{name}.vive"]\n' for name in ("client", "helper", "types")))
    for context in ((), ("--project", work)):
        pair, choice, result = query(path, *context)
        assert pair["expected"][0]["type"] == "t.Pair" and ".(..)" in options(pair)
        assert choice["expected"][0]["type"] == "t.Choice"
        assert {".Empty()", ".Both(p)", "t.empty()"} <= options(choice).keys()
        assert result["expected"][0]["type"] == "Result<t.N,t.N>"
        assert {".Ok(n)", ".Err(n)"} <= options(result).keys()
        assert not query(path, *context, pair=".(..)", choice=".Both(p)", result=".Err(n)")
    path.write_text("""import helper as h
pub fn use():word
  Empty := fn():word => 17
  elt := h.first()
  elt = ??choice
  return h.read(elt)
""")
    context = ("--project", work)
    choice, = query(path, *context)
    assert choice["expected"][0]["type"] == "pairs.types.Choice"
    assert ".Empty()" in options(choice) and "move elt" not in options(choice)
    assert not query(path, *context, choice=".Empty()")
    query(path, *context, choice="Empty()", reject="ambiguous 'Empty'")
    # The expected type can name its provider without granting access to its tags.
    provider = work / "types.vive"
    provider.write_text(provider.read_text().replace("pub variant", "pub opaque variant"))
    hidden, = query(path, *context)
    assert ".Empty()" not in options(hidden) and "elt" in options(hidden)
    assert not query(path, *context, choice="elt")


def large_draft(path):
    # A late marker used to overflow the stack while scanning ordinary tokens.
    helpers = "".join(f"fn step_{i}(x:word) -> y:word => x\n" for i in range(1024))
    path.write_text(helpers + "fn last(x:word) -> y:word => ??pick\n")
    assert not query(path, pick="x")


def local_places(path):
    path.write_text("""places: word
fn score(n) => ??body
fn delta(x:i16, flag:word): i16
  if flag != 0
    x:i16 := ??seed
    return x
  return x
""")
    body, seed = query(path)
    assert body["exit"] == "ok" and set(options(body)) == {"0", "1", "n"}
    assert seed["expected"] == [dict(name="x", type="i16", origins=[])] and "x" in options(seed)
    assert not query(path, body="n", seed="x")

    path.write_text("pub fn score(n:word):word => ??body")
    typed, = query(path)
    assert "n" in options(typed) and not query(path, body="n")

    path.write_text("""fn test(flag:word,x:word) -> y:word
  if flag != 0
    x:bool := ??shadow
    return ??one
  else
    w := 2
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
    path.write_text("""proc spend<T>(x:T,n?:T) ok n err x
  move x n
  return ok
end
fn keep(x:word) -> n:word => ??keep
fn use<T:float>(take x:T) -> n:T => ??use
""")
    keep, use = query(path)
    call = "spend(x)"
    assert call in options(keep) and call in options(use)
    assert "x" in options(use)
    assert not query(path, keep=call, use=call)

    path.write_text("""record Box<K> value:K
fn pack<T:integer>(x:T) -> n:Box<T> => ??pack
fn get<T:integer>(item:&Box<T>) -> n:T => ??get
""")
    pack, get = query(path)
    assert ".(x)" in options(pack) and "item.value" in options(get)
    assert not query(path, pack=".(x)", get="item.value")

    path.write_text("""record Pair<K> x y:K derive copy forget
record Box<K> value:K
fn point<T:float>(row:&Box<Pair<T>>) -> p:Pair<T> => ??point
fn keep(edit x:Pair<word>) -> out:Box<Pair<word>>
  box:Box<Pair<word>> := ??pack
  return move box
fn lend(src:mutbytes, other:mutbytes) -> n:bytes@src => ??view
fn restore(edit part:owner) -> n:word
  tmp:Box<owner> := ??rotate
  part = move tmp.value
  return 0
""")
    point, pack, view, rotate = query(path)
    assert "row.value" in options(point)
    assert ".(x)" in options(pack) and ".(move x)" not in options(pack)
    assert "src" in options(view) and "other" not in options(view)
    assert ".(move part)" in options(rotate)
    assert not query(path, point="row.value", pack=".(x)", view="src", rotate=".(move part)")
    query(path, view="other", reject="must derive from 'src'")

    path.write_text("variant State = Done | Active\n"
                    "fn size(input:bytes, bag:&buffer<u8>, state:&State): word => ??value\n")
    value, = query(path)
    assert {"input.len", "input.stride", "bag.capacity", "state.tag"} <= options(value).keys()
    assert "input.capacity" not in options(value)
    assert not query(path, value="bag.capacity")

    path.write_text("fn offset(): range<-9,-2,i8> => ??shift\nfn zero(): f32 => ??amount\n")
    offset, zero = query(path)
    assert "-2" in options(offset) and "0.0" in options(zero)
    assert not query(path, shift="-2", amount="0.0")

    path.write_text("fn pair() -> left right:u8 => ??pair\n"
                    "fn mixed() -> ok:bool delta:range<1,7,u8> => ??mixed\n")
    pair, mixed = query(path)
    assert "..0" in options(pair) and "false, 1" in options(mixed)
    assert not query(path, pair="..0", mixed="false, 1")

    (path.parent / "helper.vive").write_text(
        "pub domain N = 1..=255\n"
        "fn aside(x:N):N => x\npub fn step(x:N):N => aside(x)\n")
    path.write_text("import helper\npub fn go(x:helper.N):helper.N => ??value")
    value, = query(path)
    domain, = value["expected"]
    assert domain["type"] == "helper.N" and domain["bounds"] == [1, 255]
    assert set(options(value)) == {"x", "1", "helper.step(x)"}
    query(path, value="false", reject="type bool")
    assert not query(path, value="helper.step(x)")


def family(path):
    path.write_text("""fn single(value:f32) -> n:word => 1
fn both<T>(value:T) -> n:word => 0
static for F in [f32, f64]
  fn choose_{F}(value:F) -> n:word
    return ??pick
""")
    a, b = query(path)
    assert "single(value)" not in options(a)
    assert options(a).keys() == options(b).keys()
    assert [options(h)["both(value)"]["call"]["types"] for h in (a, b)] == [["f32"], ["f64"]]
    assert not query(path, pick="both(value)")


def session(doc, draft, requests, *args):
    data = [
        message("initialize", {"capabilities": {}}, 1), message("initialized", {}),
        message("textDocument/didOpen", dict(textDocument=dict(**doc, text=draft, languageId="vive"))),
        *requests, message("shutdown", id=len(requests) + 2), message("exit"),
    ]
    p = subprocess.run([SERVER, *args], input=b"".join(data), capture_output=True, check=True)
    return {r["id"]: r for r in replies(BytesIO(p.stdout)) if "id" in r}


def cursor_completion(path):
    draft = """fn ready(x:word) -> y:word => x
fn waiting(x:word) -> y:word => ??later
fn blocked(x:word) -> y:word => waiting(x)
fn choose(x:word) -> y:word => ??here
"""
    doc = dict(uri=path.as_uri(), version=1)
    line = draft.splitlines()[3]
    span = dict(start=at(3, line.index("??")), end=at(3, len(line)))
    ask = message("textDocument/completion", dict(textDocument=doc, position=span["end"]), 2)
    choices = session(doc, draft, [ask])[2]["result"]
    assert all(c["textEdit"]["range"] == span and c["filterText"] == "??here" for c in choices)
    ranked = sorted(choices, key=lambda c: c["sortText"])
    assert [c["label"] for c in ranked] == ["x", "0", "1", "ready(x)"]


def provider(work):
    library = work / "library.vive"
    library.write_text("pub import leaf (read)\n")
    leaf = dict(uri=(work / "leaf.vive").as_uri(), version=1, languageId="vive",
                text="pub fn read(n:word) -> out:word => n\n")
    doc = dict(uri=(work / "client.vive").as_uri(), version=1)
    draft = "import proc read\npub fn run(n:word):word\n  arg:word := ??arg\n  return read(arg)\n"
    pos = at(2, draft.splitlines()[2].index("??arg"))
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
    draft = """implements valid(input, index)
  match try read(input, index)
    ok(value) =>
      /* 🍋 ??ignored */ return ??yes
    err => return ??no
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
    payload = yes["places"]["value"]
    assert next(s for s in yes["slots"] if s["name"] == payload)["type"] == "word"
    assert "value" not in no["places"]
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
        selected_workers(path)
        caller_policies(path)
        repeated_operands(path)
        constructors(path)
        value_constructors(root / "choices")
        file_imports(root / "helpers")
        quoted_places(path)
        task_observations(path)
        scoped_exits(path)
        large_draft(path)
        local_places(path)
        scalar(path)
        family(path)
        cursor_completion(path)
        provider(root)
        project(root / "packet")
    print("Hole completions, split duties, loan origins, grants, executable rejection and package overlays passed")
