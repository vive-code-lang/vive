"""Check captures, auxiliary banks and linear destination tickets."""

from check import HERE, check_source, replay


def admission(work):
    path = work / "client.vive"
    source = (HERE / "closures.vive").read_text()
    check_source(path, source.replace("second(b)", "first(b)"), "disjoint")
    for ty in ("span", "view<word>"):
        check_source(path, f"""fn read(a:{ty})
  x := a[0]
fn pair(p:{ty})
  invoke parallel read(p[..]) | read(p[..])?
""")
    # The workers run concurrently even though the flow graph checks one first.
    for arms in ("read(a)|write(p)", "write(p) | read(a)"):
        check_source(path, f"""record Point x:word
fn read(p:ref<Point>)
  x := p.x
fn write(edit p:Point)
  p.x = 1
fn update(edit p:Point)
  a := &p
  invoke parallel {arms} ?
""", "live read")
        check_source(path, f"""fn read(a:span)
  x := a[0]
fn write(edit p:owner)
  p[0] = 7
fn update(edit p:owner)
  invoke parallel {arms.replace("read(a)", "read(p[..])")} ?
""", "live read span")
    check_source(path, """fn write(edit x:mutbytes)
  x[0] = 7
fn race(edit parent:mutbytes)
  child := edit parent[..1]
  invoke parallel write(child) | write(parent)?
""", "live mutable window")
    imports = """import std.tasks (Task, IndependentTask, TaskResult, task_pair, task_group)
import std.sync (Cancellation, Shared, SharedGuard, SharedEdit, shared_with, atomic_new, atomic_load, atomic_release)
"""
    # A local provider is legal outside a worker. Only the specialization
    # that actually dispatches to it should lose permission to launch.
    body = """
record Local value:word
extern c fn affinity() = vv_affinity
fn local_only(take job:Local, edit token:Cancellation) -> n:word ! e:word
  invoke affinity() either
  drop(job)
  return 0
impl Task<word,word> for Local
  run = local_only
"""
    check_source(path, imports + body)
    for program, reason in [
        (body.replace("extern c fn affinity", "extern c threadsafe fn affinity")
             .replace("impl Task", "impl IndependentTask").replace(", edit token:Cancellation", "") + """
fn batch(edit token:Cancellation, edit jobs:buffer<Local>) -> out:slots<TaskResult<word,word>>
  invoke task_group<Local,word,word> token jobs 4 out ?
""", "isolat"),
        ("""
record Ctx n:word
fn helper(edit value:word)
  invoke atomic_new 0 atom ?
  invoke atomic_load atom next either
  value = next
  invoke atomic_release atom either
fn nested(edit context:Ctx, edit value:word)
  helper(edit value)?
impl SharedEdit<word> for Ctx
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
  invoke parallel keep(first) | keep(second) ?
""", "not mobile"),
    ]:
        check_source(path, imports + program, reason)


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
        check_source(path, f"""record Shared
record Private
method worker<T>(view:{ty}) ok = err =
proc local(view:{ty}) ok = err =
  locals scratch:word
  save scratch 7
  return ok
end
proc shared(view:{ty}) ok = err =
  locals scratch:word
  {operation}
  return ok
end
bind worker<Shared> shared
bind worker<Private> local
proc dispatch<T>(a:{ty} b:{ty}) ok = err =
  parallel worker<T> a | worker<T> b -> done done done done done
done:
  return ok
end
proc forward<T>(x:{ty}) ok = err =
  call.isolated dispatch<T> {actuals} ?
  return ok
end
proc root(x:{ty}) ok = err =
  save x 19
  call forward<{policy}> x ?
  return ok
end
""", None if policy == "Private" else "shares its auxiliary bank")


def destinations(work):
    source = HERE / "destinations.vive"
    path = work / "ticket.vive"
    batch = """record Batch<T> pool:destinations<T>
fn fill(edit batch:Batch<word>)
  root := &batch
  view := &root.pool
  item := 29
  slots.claim dst view 0 ?
  slots.fill view dst item
record Tag<T> id:word
fn read(tag:Tag<destinations<word>>):word
  view := &tag
  return view.id
"""
    forwarded = batch.replace("  root := &batch", """  invoke lend<Batch<word>>(batch)?
proc lend<T>(x:T) ok = err =
  locals v:ref<T>
  ref.local v x
  call act<T> v ?
  return ok
end
method act<T>(v:ref<T>) ok = err =
bind act<Batch<word>> reserve
fn reserve(root:&Batch<word>)""")
    template = forwarded.replace("fn fill(", "fn fill<P>(")
    for program in (batch, forwarded, template):
        check_source(path, program)
        check_source(path, program.replace("edit batch", "batch"), "Declare 'edit batch'")
    check_source(path, template.replace("bind act<Batch<word>> reserve", ""))
    # No workers or nominal resources. A linear ticket alone requires settlement.
    take = "fn bad(a b:ref<destinations<word>>, take dst:destination<word>@a)\n"
    helper = "fn close(a:ref<destinations<word>>, take t:destination<word>@a)\n  slots.cancel a t\n"
    for code, reason in [
        (source.read_text().replace("slots.fill@out", "slots.cancel@out"), "outside the permitted resources"),
        (source.read_text().replace("slots.cancel b r", "slots.cancel a r"), "different arena view"),
        (take + "  slots.cancel b dst", "different arena view"),
        (helper + take + "  invoke close(b,dst) either", "different view"),
        (take + "  slots.cancel a dst\n  item := 1\n  slots.fill a dst item", "not definitely live"),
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
        check_source(path, code + "\n", reason)


def ownership(work):
    destinations(work)
    admission(work)
    shared_banks(work)
    print("Worker captures, bank sharing and destination settlement checks passed")


if __name__ == "__main__":
    replay(ownership)
