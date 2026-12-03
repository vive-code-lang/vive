-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Checksum.Stages
import Vive.Core.Reference.Library.TaskGroup.TokenMethod

/-! Identify the three actual methods and certify every route
    from the public entry to a terminal return. The loop
    heads, counters and accumulator come from the body. -/
namespace Vive.Core.Reference.Library.TaskGroup.Checksum

open Dialogue (Method Target)
open Interleaving.CallTree (boundary Selection serial linear)

structure Methods (src : Program) (p : Checked) where
  fresh : TokenMethod p .create
  dst : Target
  submit : Method p dst
  ordinary : submit.proc.decl.nativeLeaf = none
  linked : Repeated.Linked src p submit.proc
  release : TokenMethod p .release

def methods? (source : Program) (p : Checked) (q : CheckedProc) : Option (Methods source p) := do
  let calls := Dialogue.callees p q
  let find := fun name => (calls.find? (·.1 == name)).map Prod.snd
  let dst ← find "task_group"
  let submit ← Dialogue.method? p dst
  let fresh ← tokenMethod? p (← find "cancel_new") .create
  let release ← tokenMethod? p (← find "cancel_release") .release
  if plain : submit.proc.decl.nativeLeaf.isNone then
    return ⟨fresh,dst,submit,by simpa using plain,←Repeated.certify? source p submit.proc,release⟩
  none

structure Plan (src : Program) (p : Checked) (q : CheckedProc) where
  methods : Methods src p
  linear_ : linear p q
  vacant : VacantLocals q q.decl.locals.length
  create : Visit .idle p q (first q) methods.fresh.method.name unused 0
  entry_ : create.call.pre.out = (first q).slots
  refused : Finish p q (create.next false unused) false input
  denied : Terminal (.alloc false) p q (create.next true tokenArgs) methods.release.method.name 1 false input
  fill : Loop (.alloc true) (boundary p) q (create.next true tokenArgs) 1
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

private def probe (phase : Phase) (p : Checked) (q : CheckedProc) (pt : Point) (n : Nat) (l : Layout) (sum_ : Bool) :
    Option (Loop phase (boundary p) q pt n) := do
  let trials := if sum_ then q.code.toList.filterMap fun ins => match ins with
    | .step (.bin .add i _ _) .. => some (some i)
    | _ => none
    else [none]
  for i in [:q.code.size] do
    if let .step (.cmp .lt (.reg counter) _) .. := q.code[i]! then
      for slot in trials do
        if let some h := loop? phase (boundary p) q pt n ⟨l,i,counter,slot⟩ then return h
  none

def select? (src : Program) (p : Checked) (q : CheckedProc) : Option (Plan src p q) := do
  let f ← methods? src p q
  let layout ← locate q f.submit.name
  let create ← selectVisit? .idle p q (first q) f.fresh.method.name unused 0
  if eq : linear p q ∧ VacantLocals q q.decl.locals.length ∧ create.call.pre.out = (first q).slots then
    let proceed := create.next true tokenArgs
    let release := f.release.method.name
    let refused ← Transfer.finish? (reader (boundary p) .idle) q (create.next false unused) false input
    let denied ← terminal? (.alloc false) p q proceed release 1 false input
    let fill ← probe (.alloc true) p q proceed 1 layout false
    let call ← selectVisit? .done p q fill.exit f.submit.name runArgs 0
    let declined ← terminal? .done p q (call.next false runArgs) release 2 false input
    let collect ← probe .idle p q (call.next true returned) 0 layout true
    let done_ ← terminal? .done p q collect.exit release 3 true output
    return ⟨f,eq.1,eq.2.1,create,eq.2.2,refused,denied,fill,call,declined,collect,done_⟩
  none

end Vive.Core.Reference.Library.TaskGroup.Checksum
