-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Preheader

/-! Check the cells and scope at the head and latch of an emitted
    counted loop. The two target labels may exchange polarity. -/
namespace Vive.Core.Native.ViewC.Iteration
open Group (Member)
open Ordinal (Region)
open C.Views (Block)
open C.Views.Iteration (Opening Memo)
variable {p : Checked} {texts : List String}

abbrev Selected (f : Member p texts) (loc : String) (pc : Nat) (r : Region f.proc f.worker) :=
  loc ∈ r.labels ∧ pc < f.proc.code.size ∧ r.cells.isSome = true ∧ f.proc.decl.slots.length ≤ f.worker.vars.length

/-- Replacing the private lap cells preserves facts about declared objects. -/
abbrev withinFrame (f : Member p texts) (l : String) :=
  ∀ x ∈ (f.motion.plan.need l).cells, C.Views.Motion.address f.worker.vars x < f.worker.vars.length

abbrev Ready (f : Member p texts) (pc : Nat) (op : Opening) :=
  withinFrame f op.gate.yes ∧ withinFrame f op.gate.no ∧ f.proc.decl.slots.length ≤ f.worker.vars.length ∧ Group.Preheader.Ready f pc op.gate.toGuard ∧
    (∀ var ∈ f.worker.vars, var.name ∉ C.Views.Iteration.names op.locals) ∧
    (∀ m ∈ op.locals, Group.Preheader.Term f pc false m.initial) ∧ ∃ lanes, Declared f.worker.vars op.locals lanes

private def available? (f : Member p texts) (pc : Nat) :
    (xs : List Memo) → Option (PLift (∀ x ∈ xs, Group.Preheader.Term f pc false x.initial))
  | [] => some ⟨by simp⟩
  | m::rest => do
    let h ← Group.Preheader.term? f pc false m.initial
    let t ← available? f pc rest
    return ⟨List.forall_mem_cons.mpr ⟨h.down,t.down⟩⟩

def ready? (f : Member p texts) (pc : Nat) (op : Opening) : Option (PLift (Ready f pc op)) := do
  if outside : ¬(withinFrame f op.gate.yes ∧ withinFrame f op.gate.no) then none else
  if ok : f.proc.decl.slots.length ≤ f.worker.vars.length ∧ (∀ var ∈ f.worker.vars, var.name ∉ C.Views.Iteration.names op.locals) then
    let lanes ← declared? f.worker.vars op.locals
    have q := Decidable.byContradiction outside
    return ⟨q.1,q.2,ok.1,(← Group.Preheader.ready? f pc op.gate.toGuard).down,ok.2,(← available? f pc op.locals).down,lanes.val,lanes.property⟩
  none

def normal (cmp : Cmp) (b : Bool) (a c : Arg) : Ordinal.Test := ⟨a,c,cmp.edge b⟩

def test (r : Region q w) (pc : Nat) (cmp : Cmp) (pass : Bool) (a b : Arg) :=
  let frame := (r.audit.rows.getD pc {}).fields
  let t := normal cmp pass a b
  !r.spec.trip.postTest && (t.matches_ r.spec frame || t.flip.matches_ r.spec frame)

inductive Step (f : Member p texts) (pc : Nat) (loc : String) : Instr → Block → Prop where
  | clock {pass : Bool} (at_ : Selected f loc pc r) (same : test r pc cmp pass a b) :
      Step f pc loc (.step (.cmp cmp a b) y n)
        (.branch C.Views.Iteration.clock (C.label (if pass then y else n)) (C.label (if pass then n else y)))
  | increment (at_ : Selected f loc pc r) (matches_ : i.deltas = C.Views.Iteration.steps (r.cells.getD []))
      (dest : C.Views.Control.Attached f.worker i.target k) (within : withinFrame f i.target) : Step f pc loc (.jump k) (.increment i)

def check? (f : Member p texts) (pc : Nat) (loc : String) (ins : Instr) (block : Block) :
    Option (PLift (Step f pc loc ins block)) := match ins, block with
  | .step (.cmp cmp a b) y n,.branch e yes no =>
    if e != C.Views.Iteration.clock then none else
    f.ordinals.get.findSome? fun r => [true,false].findSome? fun pass =>
      if h : Selected f loc pc r ∧ test r pc cmp pass a b ∧
          Block.branch C.Views.Iteration.clock (C.label (if pass then y else n)) (C.label (if pass then n else y)) = .branch e yes no then
        some ⟨h.2.2 ▸ Step.clock h.1 h.2.1⟩
      else none
  | .jump k,.increment i =>
    f.ordinals.get.findSome? fun r =>
      if h : Selected f loc pc r ∧ i.deltas = C.Views.Iteration.steps (r.cells.getD []) ∧ C.Views.Control.Attached f.worker i.target k ∧ withinFrame f i.target then
        some ⟨.increment h.1 h.2.1 h.2.2.1 h.2.2.2⟩
      else none
  | _,_ => none

end Vive.Core.Native.ViewC.Iteration
