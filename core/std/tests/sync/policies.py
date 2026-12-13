"""Check effect permits and progress through workers, providers and callbacks."""
from functools import partial
import json
import subprocess

from check import HERE, VIVE, check_source, replay


def authority(path):
    # A fixed implementation can require less authority than its method.
    declared = """places: word
interface Work
  fn run(n:Self):word !{spawn}
fn leaf(n:word) !{} => n
impl Work for word
  run = leaf
pub fn direct(n:word):word => leaf(n)
fn relay(n:word):word => Work.run(n)
"""
    check_source(path, declared + "pub fn via(n:word):word !{spawn} => relay(n)")
    result = subprocess.check_output([VIVE, "run", path, "via", "17"])
    assert json.loads(result) == {"status": "ok", "result": 17}
    check_source(path, declared + "pub fn via(n:word):word => relay(n)", "requires !{spawn}")


def policies(work):
    """Refusal and hidden dispatch can change both the handle and the wait."""
    path = work / "policies.vive"
    check = partial(check_source, path)

    authority(path)

    forwarded = """extern c threadsafe fn read_fd(fd:word) = reader effect read@fd
proc adjust(x:word gate:word spare:word fd:word) ok = err =
  call read_fd fd ?
  add x x gate
  return ok
end
proc apply(x:word gate:word spare:word fd:word result?:word) ok = result err =
  call.permit[read@fd] adjust x => result gate spare fd ?
  return ok
end
"""
    check(forwarded)
    check(forwarded.replace("[read@fd]", "[read@gate]"), "effect 'read' on fd is outside the permitted resources")

    children = """frame Tail gate:word
end
extern c threadsafe fn read_fd(fd:word) = reader effect read@fd
proc access in left:mutslice<word> right:mutslice<word> fd:word a:word b:word %Tail ok = err =
  call read_fd fd ?
  return ok
end
proc forward in left:mutslice<word> right:mutslice<word> fd:word a:word b:word %Tail ok = err =
  call.permit[read@right,read@fd] access left right fd a b %Tail ?
  return ok
end
"""
    check(children)
    check(children.replace("read@right,read@fd", "read@gate"), "effect 'read' on fd is outside the permitted resources")
    check(children.replace("  call read_fd fd ?", "  slice.len fd left\n  call read_fd fd ?"), "outside the permitted resources")
    check(children.replace("access left right fd a b", "access with left right fd a b"))
    check(children.replace("access left right fd a b %Tail ?", "access ?"))
    check(children.replace("Tail gate:word", "Tail else:word"))

    callback = """module callbacks
interface Visitor
  fn line(edit self:Self, part:bytes) -> size:word
record Resource fd:word
extern c threadsafe fn sync(fd:word) = flush effect sync@fd
extern c threadsafe noescape fn walk<C>(edit state:C, data:bytes) -> n:word = walk via Visitor.line<C> effect pure
fn run(edit ctx:Resource, part:bytes) -> size:word
  fd := ctx.fd
  invoke sync(fd)?
  return part.len
impl Visitor for Resource
  line = run
pub fn allowed(edit pair:Resource, data:bytes) -> n:word
  permit[sync@pair.fd] invoke walk(pair,data,n)?
"""
    check(callback)
    check(callback.replace("  fd := ctx.fd\n  invoke sync(fd)?",
                           "  with edit ctx\n    permit[sync@ctx.fd] invoke sync(ctx.fd)?"))
    # The provider can invoke this callback again on a different handle.
    check(callback.replace("return part.len", "ctx.fd = 99\n  return part.len"), "unproven resource")
    check(callback.replace("effect sync", "effect lock.acquire"), "outside the permitted resources")
    check(callback.replace("effect pure", ""), "unknown provider effects")
    check(callback.replace("allowed(", "allowed [deadlock_free]("), "unknown wait behavior")
    promised_callback = callback.replace("fn line(", "fn line [deadlock_free](")
    check(promised_callback.replace("effect sync", "nowait sync"))
    check(promised_callback, "unknown wait behavior")

    # The permitted handle is captured before its field is edited.
    captured = """record Resource fd:word
extern c threadsafe fn sync(fd:word, stamp:word) = flush effect sync@fd
fn replace(edit ctx:Resource):word
  ctx.fd = 99
  return 1
fn send(edit ctx:Resource)
  permit[sync@ctx.fd] invoke sync(ctx.fd, replace(edit ctx)?)?
pub fn outer(edit ctx:Resource)
  permit[sync@ctx.fd] invoke send(ctx)?
"""
    check(captured)
    proof = json.loads(subprocess.check_output([VIVE, "coverage", path, "outer"]))
    assert proof["exports"][0]["proofs"]["sourceFramed"]["status"] == "proved"
    check(captured.replace("@ctx.fd] invoke sync", "@1] invoke sync"), "outside the permitted resources")

    ordered = """extern c threadsafe fn make() -> id:word = fresh effect lock.new@id
extern c threadsafe fn acquire(id:word) = acquire effect lock.acquire@id
extern c threadsafe fn release(id:word) = release effect lock.release@id
fn use(a:word,b:word)
  invoke acquire(a)?
  if try invoke acquire(b)
    invoke release(b) either
  invoke release(a) either
fn root [deadlock_free]()
  invoke make(x)?
  invoke make(y)?
  invoke parallel use(x,y) | use(x,y) either
"""
    check(ordered)
    check(ordered.replace("| use(x,y)", "| use(y,x)"), "circular wait")
    check(ordered[:ordered.index("fn root")].replace("use(", "use [deadlock_free]("), "locks that may alias")
    check(ordered.replace("    invoke release(b)", "    invoke release(a)"), "unlock does not match")
    cancel = "extern c threadsafe fn poll(id:word) = poll nowait cancel@id\n"
    check(cancel + ordered.replace("  invoke acquire(a)?", "  invoke acquire(a)?\n  invoke poll(a)?"),
          "worker returns while holding a lock")

    # A silent worker can also strand a join after its sibling returns.
    spin = HERE.parents[2] / "design/protocol-obligations/fifo-progress/busy.vive"
    path.write_text(spin.read_text() + """
fn idle()
  return
pub fn joined() !{spawn}
  invoke parallel main() | idle() either
""")
    for name in ("main", "joined"):
        proof = json.loads(subprocess.check_output([VIVE, "coverage", path, name, "--waits"]))
        assert proof["status"] == "unsupported" and "local cycle" in proof["firstUnsupported"]["reason"], proof

    promised = """record Tag
method task<T> deadlock_free(id:word) ok = err =
extern c threadsafe fn update(id:word) = store nowait store@id
fn work(id:word)
  invoke update(id)?
bind task<Tag> work
fn main(id:word)
  invoke task<Tag>(id)?
"""
    check(promised)
    check(promised.replace("nowait", "effect"), "unknown wait behavior")

    joined = """import std.sync (Shared, shared_lock, shared_unlock, shared_clone, shared_release)
fn edit_one(edit s:Shared<word>)
  invoke shared_lock s held n either
  invoke shared_unlock held n s either
fn idle()
  return
fn root [deadlock_free](edit s:Shared<word>)
  invoke shared_clone s other either
  invoke parallel edit_one(other) | edit_one(s) either
  invoke shared_release other either
"""
    check(joined)
    check(joined.replace("  invoke parallel edit_one(other) | edit_one(s) either", """  invoke shared_lock s held n either
  invoke parallel edit_one(other) | idle() either
  invoke shared_unlock held n s either"""), "circular wait")
    print("Effect permits, callback isolation and wait-cycle checks passed")


if __name__ == "__main__":
    replay(policies)
