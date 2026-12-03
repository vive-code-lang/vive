-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Methods
import Vive.Core.Reference.Library.TaskGroup.Scheduled.Claim
import Vive.Core.Reference.Library.Dialogue.Scheduled.Reader

/-! One scheduled lane pass ends at a return or at the actual
    fill instruction. The mark retains the ticket and payload
    from this invocation and the continuation resumes at entry. -/
namespace Vive.Core.Reference.Library.TaskGroup.Scheduled

open Interleaving.CallTree (Eval)
open Interleaving.Hosted (Driver)
open Dialogue (Env Cells)
open Dialogue.Scheduled (Route Needs At Summary)
variable {q : CheckedProc} {s : Cells} {d : Driver σ}

def again (p : Checked) (q : CheckedProc) : Dialogue.Scheduled.Ending Mark :=
  fun driver policy returned values log tag slots =>
    if returned then log = [] ∧ tag = true ∧ Prefix values slots else
      ∃ pool index v rest, Lane.selects values[3]! values[4]! values[5]! pool index v ∧
        log = .fill pool index v :: rest ∧ run driver p policy q (Lane.front values) rest tag slots

private def done {s : Cells} (here : q.code[pc]? = some (.ret true)) : At observe p q pc s (again p q) where
  route := .done true (s.toList.take 3).toArray
  covers := by
    intro _ d e _ _ _ _ except expected path
    obtain ⟨rfl,rfl,rfl⟩ := path.finished here
    apply Dialogue.Scheduled.Exception.normal
    refine ⟨[],[],true,_,rfl,expected,rfl,rfl,?_⟩
    simp [Prefix,Dialogue.site,Adapter.site,Env.slots,Adapter.Env.slots]

private theorem jump (h : Lane.Starts q pc) (tail : Eval observe d p policy ⟨q,pc,xs⟩ ys tag out) :
    Eval observe d p policy ⟨q,0,xs⟩ ys tag out := by
  rcases h with rfl|site
  · exact tail
  · exact tail.goto site

private def fill (here : q.code[pc]? = some (.step (.destination (.fill v i j)) y z))
    (back : Lane.Starts q y) (vacant : VacantLocals q n)
    (shape : Lane.vacate s i j = Lane.returned (Lane.vacate s i j) n) : At observe p q pc s (again p q) where
  route := .done false (Lane.packet s v i j)
  covers := by
    intro _ d e _ log tag out except expected path
    obtain ⟨m,eff,xs,step,rfl,rest⟩ := path.effect here rfl
    obtain ⟨pool,k,x,sel,rfl⟩ := Lane.fill_effect.mp step.destination
    apply Dialogue.Scheduled.Exception.normal
    refine ⟨[],_,false,_,rfl,expected,pool,k,x,xs,?_,?_,?_⟩
    · obtain ⟨a,b,c⟩ := Lane.fillPacket (s := s) e v i j
      rw [a,b,c]; exact sel
    · obtain ⟨a,b,c⟩ := Lane.reads sel
      simp [observe,instruction,Interleaving.CallTree.portable,a,b,c]
    · apply jump back
      change Eval _ _ _ _ ⟨q,y,((e.slots s).set! i none).set! j none⟩ xs tag out at rest
      rw [Lane.frameRestored (v := v) e vacant shape] at rest
      exact rest

def boundary (p : Checked) (q : CheckedProc) : Dialogue.Scheduled.Local observe p q (again p q) := fun pc s =>
  match loc : q.code[pc]? with
  | some (.ret true) => some (done loc)
  | some (.step (.destination (.fill _ i j)) y _) => do
    let back ← Lane.starts? q y
    let after := Lane.vacate s i j
    let n := q.decl.locals.length
    if h : VacantLocals q n ∧ after = Lane.returned after n then some (fill loc back.down h.1 h.2) else none
  | _ => none

structure Pass (l : Lane.Linked source p q) where
  methods : LaneMethods l
  claim : Claimable p l.claim.proc
  plan : Summary observe p q Lane.inputs (again p q)
  same : plan.route = Route.of l.loop.bindings.script

def pass? (l : Lane.Linked source p q) : Option (Pass l) := do
  let q_ ← methods? l
  let claim ← claimable? p l.claim.proc
  let plan ← Dialogue.Scheduled.summarize? quiet l.loop.bindings.ports p q Lane.inputs (fun _ => boundary p q)
  if same : plan.route = Route.of l.loop.bindings.script then some ⟨q_,claim.down,plan,same⟩ else none

end Vive.Core.Reference.Library.TaskGroup.Scheduled
