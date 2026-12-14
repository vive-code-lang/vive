-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Hoisted.Condition
import Vive.Core.Native.ViewC.Group.Access
import Vive.Core.Native.ViewC.Iteration.Selection

/-! Verify both projections of a flag-dependent check. An
    enabled flag requires the ordinal proof for this exact
    source address. Value checking and refusal are independent. -/
namespace Vive.Core.Native.ViewC.Hoisted
open Group (Member AccessPlan)
open C.Views (Block Transfer Packed)
open C.Views.Hoisted (Condition Set)
variable {p : Checked} {root : String} {texts : List String}

abbrev Ready (f : Member p texts) (pc : Nat) (s : Set) :=
  f.proc.decl.slots.length ≤ f.worker.vars.length ∧ Iteration.withinFrame f s.target ∧ Group.Preheader.Ready f pc s.guard_

def ready? (f : Member p texts) (pc : Nat) (s : Set) : Option (PLift (Ready f pc s)) := do
  if ok : f.proc.decl.slots.length ≤ f.worker.vars.length ∧ Iteration.withinFrame f s.target then
    return ⟨ok.1,ok.2,(← Group.Preheader.ready? f pc s.guard_).down⟩
  none

abbrev byte (g : Condition) (t : Transfer) (op : Op) (vars : C.Views.Vars) (y n : Nat) :=
  t.success = C.label y ∧ t.failure = some (C.label n) ∧
    ∀ b : Bool, byteWith (!b) t.checks.size vars (g.enabled false b) t op

abbrev packed (g : Condition) (t : C.Views.Packed) (label : String) (op : Op) (vars : C.Views.Vars) (y n : Nat) (size : Bool) :=
  t.refusal = some (g.decision true,label) ∧ ∀ b : Bool, packedWith (!b) size vars y n (g.packed b label t) op

inductive Form (f : Member p texts) (a : AccessPlan p root f.proc) (pc : Nat) (loc : String) (op : Op) (y n : Nat) : Block → Prop where
  | octet {r : Region f.proc f.worker} {g : Condition} (visit : covers r loc pc op g.slot)
      (match_ : byte g t op f.worker.vars y n) (narrow : t.checks.size = false → a.fits pc op) :
      Form f a pc loc op y n (.byte (some (g.decision false)) t)
  | field {r : Region f.proc f.worker} {g : Condition} (visit : covers r loc pc op g.slot)
      (match_ : packed g t label op f.worker.vars y n size) (narrow : size = false → a.fits pc op) :
      Form f a pc loc op y n (.packed t)

private def active? (f : Member p texts) (pc : Nat) (loc : String) (op : Op) (slot : Nat) :
    Option {r : Region f.proc f.worker // covers r loc pc op slot} :=
  f.flags.get.findSome? fun r => if h : covers r loc pc op slot then some ⟨r,h⟩ else none

def form? (f : Member p texts) (a : AccessPlan p root f.proc) (pc : Nat) (loc : String) (op : Op) (y n : Nat)
    (b : Block) : Option (PLift (Form f a pc loc op y n b)) :=
  match b with
  | .byte (some cond_) t => do
    let g ← Condition.read? false cond_
    let r ← active? f pc loc op g.slot
    if ok : g.decision false = cond_ ∧ byte g t op f.worker.vars y n ∧ (t.checks.size = false → a.fits pc op) then
      return ⟨ok.1 ▸ Form.octet r.property ok.2.1 ok.2.2⟩
    none
  | .packed t => do
    let (expr,label) ← t.refusal
    let g ← Condition.read? true expr
    let r ← active? f pc loc op g.slot
    [true,false].findSome? fun size =>
      if ok : packed g t label op f.worker.vars y n size ∧ (size = false → a.fits pc op) then
        some ⟨.field r.property ok.1 ok.2⟩
      else none
  | _ => none

end Vive.Core.Native.ViewC.Hoisted
