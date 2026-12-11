"""Run joined ownership, launch refusal and cooperative cancellation on real pthreads."""
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
CORE = Path(os.environ.get("VIVE_CORE", HERE.parents[2]))
NATIVE = CORE / ".lake/build/bin/nativeC"


def admission(work):
    vive = CORE / ".lake/build/bin/vive"
    path = work / "client.vive"
    source = (HERE / "closures.vive").read_text()
    path.write_text(source.replace("second(b)", "first(b)"))
    overlap = subprocess.run([vive, "check", path], capture_output=True, text=True)
    assert overlap.returncode == 1 and "disjoint" in overlap.stderr, overlap
    # The workers run concurrently even though the flow graph checks one first.
    for arms in ("read(a) | write(p)", "write(p) | read(a)"):
        path.write_text(f"""record Point x:word
private fn read(p:ref<Point>)
  x = p.x
private fn write(edit p:Point)
  p.x = 1
fn update(edit p:Point)
  a = &p
  parallel {arms} ?
""")
        result = subprocess.run([vive, "check", path], capture_output=True, text=True)
        assert result.returncode == 1 and "live read" in result.stderr, result
    imports = "import " + os.path.relpath(HERE / "tasks.vive", work.resolve()) + "\n"
    # A local provider is legal outside a worker. Only the specialization
    # that actually dispatches to it should lose permission to launch.
    body = """
record Local value:word
extern c affinity() = vv_affinity
private fn local_only(take job:Local, edit token:Cancellation) -> n:word ! e:word
  affinity() either
  drop(job)
  return 0
impl Task for Local
  type Value = word
  type Error = word
  run = local_only
"""
    path.write_text(imports + body)
    subprocess.run([vive, "check", path], check=True)
    for program, reason in [
        (body.replace("extern c affinity", "extern c threadsafe affinity")
             .replace("impl Task", "impl IndependentTask").replace(", edit token:Cancellation", "") + """
fn batch(edit token:Cancellation, edit jobs:buffer<Local>) -> out:slots<TaskResult<word,word>>
  invoke task_group<Local,word,word> token jobs 4 out ?
""", "isolat"),
        ("""
record Ctx n:word
private fn helper(edit value:word)
  atomic_new 0 atom ?
  atomic_load atom next either
  value = next
  atomic_release atom either
private fn nested(edit context:Ctx, edit value:word)
  helper(edit value)?
impl SharedEdit for Ctx
  type Value = word
  apply = nested
fn update(edit s:Shared<word>, edit context:Ctx)
  shared_with(edit s, edit context)?
""", "isolat"),
        (body + """
fn launch(edit token:Cancellation, take l:Local, take r:Local) -> a:TaskResult<word,word>, b:TaskResult<word,word> ! l, r
  invoke task_pair(token,l,r,a,b)?
""", "threadsafe"),
        ("""
fn keep(edit held:SharedGuard<word>)
  return
fn dispatch(edit first:SharedGuard<word>, edit second:SharedGuard<word>)
  parallel keep(first) | keep(second) ?
""", "not mobile"),
    ]:
        path.write_text(imports + program)
        result = subprocess.run([vive, "check", path], capture_output=True, text=True)
        assert result.returncode == 1 and reason in result.stderr, result


def shared_banks(work):
    # Adjacent windows have distinct storage ranges but still carry the
    # same bank address through the dispatcher into both pthreads.
    path = work / "banks.vive"
    for ty, actuals, operation, policy in [
        ("mutbytes", "x[0,1] x[1,1]", "save view 7", "Shared"),
        ("mutbytes", "x[0,1] x[1,1]", "save view 7", "Private"),
        ("bytes", "x x", "restore scratch view ?", "Shared"),
        ("bytes", "x x", "cleanup", "Shared"),
    ]:
        path.write_text(f"""record Shared
record Private
method worker<T> in view:{ty} ok = err =
private proc local in view:{ty} ok = err =
  locals scratch:word
  save scratch 7
  return ok
end
private proc shared in view:{ty} ok = err =
  locals scratch:word
  {operation}
  return ok
end
bind worker<Shared> shared
bind worker<Private> local
private proc dispatch<T> in a:{ty} b:{ty} ok = err =
  parallel worker<T> a | worker<T> b -> done done done done done
done:
  return ok
end
proc forward<T> in x:{ty} ok = err =
  call.isolated dispatch<T> {actuals} ?
  return ok
end
proc root in x:{ty} ok = err =
  save x 19
  call forward<{policy}> x ?
  return ok
end
""")
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", path], capture_output=True, text=True)
        if policy == "Private":
            assert result.returncode == 0, result.stderr
        else:
            assert result.returncode == 1 and "shares its auxiliary bank" in result.stderr, result


def destinations(work):
    source = HERE / "destinations.vive"
    for entry, args, expected in [
        ("reserve", ["0"], 0), ("reserve", ["128"], 43),
        ("contest", [], 1), ("scatter", [], 1725),
    ]:
        result = subprocess.check_output([NATIVE, "reference", source, entry, *args])
        assert json.loads(result) == {"status": "ok", "result": expected}

    path = work / "ticket.vive"
    # No workers or nominal resources. A linear ticket alone requires settlement.
    take = "fn bad(a b:ref<destinations<word>>, take dst:destination<word>@a)\n"
    helper = "fn close(a:ref<destinations<word>>, take t:destination<word>@a)\n  slots.cancel a t\n"
    for code, reason in [
        (source.read_text().replace("slots.fill@out", "slots.cancel@out"), "outside the permitted resources"),
        (take + "  slots.cancel b dst", "different arena view"),
        (helper + take + "  invoke close(b,dst) either", "different view"),
        (take + "  slots.cancel a dst\n  item = 1\n  slots.fill a dst item", "not definitely live"),
        (take + "  let other:destination<word>@a\n  dup other dst", "copying"),
        (take + "  drop(dst)", "no implicit disposer"),
        (take + "  return", "must be vacant"),
        ("""fn early(take pool:destinations<word>) -> cells:slots<word> ! pool
  let view:ref<destinations<word>>, dst:destination<word>@view
  view = &pool
  slots.claim dst view 0 ?
  slots.finish cells pool
  slots.cancel view dst""", "live read span or reference"),
    ]:
        path.write_text(code + "\n")
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", path], capture_output=True, text=True)
        assert result.returncode == 1 and reason in result.stderr, result


def policies(work):
    """Refusal and hidden dispatch can change both the handle and the wait."""
    path = work / "policies.vive"

    def check(source, reason=None):
        path.write_text(source)
        result = subprocess.run([CORE / ".lake/build/bin/vive", "check", path],
                                capture_output=True, text=True)
        if reason:
            assert result.returncode == 1 and reason in result.stderr, result
        else:
            assert result.returncode == 0, result.stderr

    forwarded = """private foreign trusted threadsafe nounwind proc read_fd c reader effect read@fd in fd:word ok = err =
private proc adjust in x:word gate:word spare:word fd:word ok = err =
  call read_fd fd ?
  add x x gate
  return ok
end
proc apply in x:word gate:word spare:word fd:word result?:word ok = result err =
  call.permit[read@fd] adjust x => result gate spare fd ?
  return ok
end
"""
    check(forwarded)
    check(forwarded.replace("[read@fd]", "[read@gate]"), "effect 'read' on fd is outside the permitted resources")

    children = """frame Tail gate:word
end
private foreign trusted threadsafe nounwind proc read_fd c reader effect read@fd in fd:word ok = err =
private proc access in left:mutslice<word> right:mutslice<word> fd:word a:word b:word %Tail ok = err =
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

    callback = """module callbacks;
interface Visitor { fn line(edit self:Self, part:bytes) -> size:word; }
record Resource { fd:word; }
extern c threadsafe sync(fd:word) = flush effect sync@fd;
extern c threadsafe noescape walk<C>(edit state:C, data:bytes) -> n:word = walk via Visitor.line<C> effect pure;
fn run(edit ctx:Resource, part:bytes) -> size:word {
  fd = ctx.fd;
  invoke sync(fd)?;
  return part.len;
}
impl Visitor for Resource { line = run; }
pub fn allowed(edit pair:Resource, data:bytes) -> n:word {
  permit[sync@pair.fd] walk(pair,data,n)?;
}
"""
    check(callback)
    check(callback.replace("  fd = ctx.fd;\n  invoke sync(fd)?;",
                           "  with edit ctx { permit[sync@ctx.fd] sync(ctx.fd)?; }"))
    # The provider can invoke this callback again on a different handle.
    check(callback.replace("return part.len;", "ctx.fd = 99; return part.len;"), "unproven resource")
    check(callback.replace("effect sync", "effect lock.acquire"), "outside the permitted resources")
    check(callback.replace("effect pure", ""), "unknown provider effects")
    check(callback.replace("allowed(", "allowed [deadlock_free]("), "unknown wait behavior")
    promised_callback = callback.replace("fn line(", "fn line [deadlock_free](")
    check(promised_callback.replace("effect sync", "nowait sync"))
    check(promised_callback, "unknown wait behavior")

    ordered = """extern c threadsafe make() -> id:word = fresh effect lock.new@id
extern c threadsafe acquire(id:word) = acquire effect lock.acquire@id
extern c threadsafe release(id:word) = release effect lock.release@id
private fn use(a:word,b:word)
  invoke acquire(a)?
  if try invoke acquire(b)
    invoke release(b) either
  invoke release(a) either
fn root [deadlock_free]()
  invoke make(x)?
  invoke make(y)?
  parallel use(x,y) | use(x,y) either
"""
    check(ordered)
    check(ordered.replace("| use(x,y)", "| use(y,x)"), "circular wait")
    check(ordered[:ordered.index("fn root")].replace("use(", "use [deadlock_free]("), "locks that may alias")
    check(ordered.replace("    invoke release(b)", "    invoke release(a)"), "unlock does not match")
    cancel = "extern c threadsafe poll(id:word) = poll nowait cancel@id\n"
    check(cancel + ordered.replace("  invoke acquire(a)?", "  invoke acquire(a)?\n  invoke poll(a)?"),
          "worker returns while holding a lock")

    # A silent worker can also strand a join after its sibling returns.
    spin = HERE.parents[2] / "design/protocol-obligations/fifo-progress/busy.vive"
    path.write_text(spin.read_text() + """
fn idle()
  return
fn joined()
  parallel main() | idle() either
""")
    for name in ("main", "joined"):
        proof = json.loads(subprocess.check_output([CORE / ".lake/build/bin/vive", "coverage", path, name, "--waits"]))
        assert proof["status"] == "unsupported" and "local cycle" in proof["firstUnsupported"]["reason"], proof

    promised = """record Tag
method task<T> deadlock_free in id:word ok = err =
extern c threadsafe update(id:word) = store nowait store@id
private fn work(id:word)
  invoke update(id)?
bind task<Tag> work
fn main(id:word)
  invoke task<Tag>(id)?
"""
    check(promised)
    check(promised.replace("nowait", "effect"), "unknown wait behavior")

    imports = "import " + os.path.relpath(HERE.parents[1] / "sync.vive", work.resolve()) + "\n"
    joined = imports + """private fn edit_one(edit s:Shared<word>)
  shared_lock s held n either
  shared_unlock held n s either
private fn idle()
  return
fn root [deadlock_free](edit s:Shared<word>)
  shared_clone s other either
  parallel edit_one(other) | edit_one(s) either
  shared_release other either
"""
    check(joined)
    check(joined.replace("  parallel edit_one(other) | edit_one(s) either", """  shared_lock s held n either
  parallel edit_one(other) | idle() either
  shared_unlock held n s either"""), "circular wait")


def check(work):
    destinations(work)
    admission(work)
    policies(work)
    shared_banks(work)
    for left, right, value in [(0, 0, 39), (0, 1, 19), (1, 0, 290), (1, 1, 23)]:
        result = subprocess.check_output(
            [NATIVE, "reference", HERE / "results.vive", "outcomes", str(left), str(right)]
        )
        assert json.loads(result) == {"status": "ok", "result": value}

    units = [HERE / "main.c", CORE / "runtime/sync.c"]
    for file, entry, export in [
        ("flight", "run", "vive_flight"),
        ("results", "outcomes", "vive_outcomes"),
        ("results", "sum_byte", "vive_sum_byte"),
        ("results", "sum_point", "vive_sum_point"),
        ("store", "run", "vive_store"),
        ("stop", "cancel_join", "vive_cancel"),
        ("tasks", "pair", "vive_pair"),
        ("tasks", "grouped", "vive_grouped"),
        ("fallback", "dispatch", "vive_fork"),
        ("lock", "after_error", "vive_after_error"),
        ("closures", "compute", "vive_compute"),
        ("closures", "settle", "vive_settle"),
        ("destinations", "reserve", "vive_reserve"),
        ("destinations", "contest", "vive_contest"),
        ("destinations", "scatter", "vive_scatter"),
    ]:
        unit = work / (export + ".c")
        with unit.open("w") as out:
            subprocess.run([NATIVE, "export", HERE / (file + ".vive"), entry, export,
                            "--trust-foreign-module", HERE / "fallback.vive" if file == "fallback"
                            else HERE.parents[1] / "sync.vive"],
                           check=True, stdout=out)
        units.append(unit)
    binary = work / "sync"
    for flags in [[], ["-DREFUSE_LAUNCH", "-Dpthread_create=refuse_launch"]]:
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-pthread",
                        "-I", CORE / "runtime", *flags, *units, "-o", binary], check=True)
        subprocess.run([binary], check=True)
        attempted = subprocess.run([binary, "foreign"])
        assert attempted.returncode == (70 if flags else 0), attempted
    print("Joined typed outcomes, shared updates, cancellation and launch refusal passed")


if __name__ == "__main__":
    with TemporaryDirectory() as temp:
        check(Path(temp))
