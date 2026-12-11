-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.Stages
import Vive.Core.Reference.Library.TaskGroup.Client

/-! Identify the three actual methods and certify every route
    from the public entry to a terminal return. The loop
    heads, counters and accumulator come from the body. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Dialogue (Method Target)
open Interleaving.CallTree (Boundary boundary Selection serial linear)

abbrev Methods := Client Repeated.Linked

structure Entry (src : Program) (p : Checked) (q : CheckedProc) where
  methods : Methods src p
  linear_ : linear p q
  vacant : VacantLocals q q.decl.locals.length
  create : Visit .idle p q (first q) methods.fresh.method.name unused 0
  entry_ : create.call.pre.out = (first q).slots
  refused : Finish p q (create.next false unused) false input
  denied : Terminal (.alloc false) p q (create.next true tokenArgs) methods.release.method.name 1 false input
  fill : Loop (.alloc true) (boundary p) q (create.next true tokenArgs) 1

structure Plan (src : Program) (p : Checked) (q : CheckedProc) extends Entry src p q where
  run_ : Visit .done p q fill.exit methods.submit.name runArgs 0
  declined : Terminal .done p q (run_.next false runArgs) methods.release.method.name 2 false input
  collect : Loop .idle (boundary p) q (run_.next true returned) 0
  final_ : Terminal .done p q collect.exit methods.release.method.name 3 true output

abbrev Plan.term (s : Plan src p q) := s.methods.linked.task.step

private def locate (q : CheckedProc) (name : String) : Option Layout :=
  q.code.toList.findSome? fun ins => match ins with
    | .step (.call callee _ [t,j,_,r] _) .. =>
      if callee == name then some ⟨4+q.decl.locals.length,t,j,r⟩ else none
    | _ => none

private def probe (phase : Phase) (graph : Checked) (q : CheckedProc) (pt : Point) (n : Nat) (l : Layout) (sum_ : Bool) :
    Option (Loop phase graph q pt n) := do
  let trials := if sum_ then q.code.toList.filterMap fun ins => match ins with
    | .step (.bin .add i _ _) .. => some (some i)
    | _ => none
    else [none]
  for i in [:q.code.size] do
    if let .step (.cmp .lt (.reg counter) _) .. := q.code[i]! then
      for slot in trials do
        if let some h := loop? phase graph q pt n ⟨l,i,counter,slot⟩ then return h
  none

private def entry? (view : Boundary p) (q : CheckedProc) (f : Methods src p) (layout : Layout) :
    Option (Entry src p q) := do
  let create ← selectVisit? .idle view q (first q) f.fresh.method.name unused 0
  if eq : linear p q ∧ VacantLocals q q.decl.locals.length ∧ create.call.pre.out = (first q).slots then
    let proceed := create.next true tokenArgs
    let release := f.release.method.name
    let refused ← view.read fun graph => Transfer.finish? (reader graph .idle) q (create.next false unused) false input
    let denied ← terminal? (.alloc false) view q proceed release 1 false input
    let fill ← view.read fun graph => probe (.alloc true) graph q proceed 1 layout false
    return ⟨f,eq.1,eq.2.1,create,eq.2.2,refused,denied,fill⟩
  none

def select? (src : Program) (p : Checked) (q : CheckedProc) (caller : Caller src p q := {}) :
    Option (Plan src p q) := do
  let f ← caller.client? Repeated.link?
  let layout ← locate q f.submit.name
  let view : Boundary p := ⟨boundary p,rfl⟩
  let path ← entry? view q f layout
  let release := path.methods.release.method.name
  let call ← selectVisit? .done view q path.fill.exit path.methods.submit.name runArgs 0
  let declined ← terminal? .done view q (call.next false runArgs) release 2 false input
  let collect ← probe .idle view.val q (call.next true returned) 0 layout true
  let done_ ← terminal? .done view q collect.exit release 3 true output
  return ⟨path,call,declined,collect,done_⟩

end Vive.Core.Reference.Library.TaskGroup.Checksum
