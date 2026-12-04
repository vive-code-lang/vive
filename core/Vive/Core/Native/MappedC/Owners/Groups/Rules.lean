-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.MappedC.Bodies.Group
import Vive.Core.Difference.Plan
import Vive.Core.Native.MappedC.Vectors.Rules

/-! An initialized owner is represented by its entire word array at
a call boundary. These local rules extend the regular mapped worker
group, which checks transfers through the real call sites. -/
namespace Vive.Core.Native.MappedC.Owners.Groups

open Bodies (Context Row hasWord emit erase)
open Vive.C.Mapped.Body (Block)

def ready (w : Context) (pc i : Nat) := (i,.fullOwner) ∈ w.row pc
abbrev gives := Vectors.gives
instance : Decidable (ready w pc i) := by unfold ready; infer_instance
instance : Decidable (gives w pc d y ty) := by unfold gives; infer_instance

def localSites (graph : Checked) (w : Context) (pc : Nat) :=
  let frames := Optimizer.Elision.Frames.prepare (CallFrame.bodies graph) {} w.proc
  Optimizer.Elision.selectSites w.proc frames {} {} #[pc]

def failure (graph : Checked) (w : Context) (pc src : Nat) (idx : Arg) (n : Nat) : Option String → Prop
  | none => (localSites graph w pc).pcs.contains pc ∨ (GapPlan.planAccesses w.proc).proves (.indexed pc src idx 1)
  | some tag => tag = C.label n ∧ w.next n (w.row pc)
instance : Decidable (failure graph w pc src idx n fall) := by cases fall <;> unfold failure <;> infer_instance

def creates (w : Context) (pc d y n : Nat) := gives w pc d y .fullOwner ∧ w.next n (w.row pc)
def moves (w : Context) (pc src dst y : Nat) := ready w pc src ∧ w.valid dst .fullOwner ∧
  w.next y (emit (erase (w.row pc) src) dst .fullOwner)
def frees (w : Context) (pc d y : Nat) := ready w pc d ∧ w.next y (erase (w.row pc) d)
instance : Decidable (creates w pc d y n) := by unfold creates; infer_instance
instance : Decidable (moves w pc i d y) := by unfold moves; infer_instance
instance : Decidable (frees w pc d y) := by unfold frees; infer_instance

def access (graph : Checked) (w : Context) (pc src : Nat) (idx : Arg) (n : Nat) (fall : Option String) :=
  ready w pc src ∧ hasWord (w.row pc) idx ∧ failure graph w pc src idx n fall
instance : Decidable (access graph w pc i x n b) := by unfold access; infer_instance

inductive Handles (graph : Checked) (w : Context) (pc : Nat) : Instr → Block → Prop where
  | vector (rule : Vectors.Rule w pc instr op) : Handles graph w pc instr (.owner (.vector op))
  | new (arg : hasWord (w.row pc) x) (dest : creates w pc d y n) :
      Handles graph w pc (.step (.alloc d x) y n) (.owner (.allocate {flavor := .zeroed} d x (C.label y) (C.label n)))
  | supply (args : ∀ x ∈ xs,hasWord (w.row pc) x) (fit : xs.length.toUInt64.toNat = xs.length)
      (dest : creates w pc d y n) :
      Handles graph w pc (.step (.fromWords d xs) y n) (.owner (.fromWords d xs (C.label y) (C.label n)))
  | read (source : access graph w pc src idx n fall) (dest : gives w pc dst y .word) :
      Handles graph w pc (.step (.load dst src idx) y n) (.owner (.load dst src idx (C.label y) fall))
  | write (source : access graph w pc src idx n fall) (arg : hasWord (w.row pc) x) (dest : gives w pc src y .fullOwner) :
      Handles graph w pc (.step (.store src idx x) y n) (.owner (.store src idx x (C.label y) fall))
  | move (dest : moves w pc src dst y) :
      Handles graph w pc (.step (.move src dst) y n) (.assign dst (.value (.reg src)) (C.label y))
  | free (dest : frees w pc d y) :
      Handles graph w pc (.step (.drop d) y n) (.owner (.drop d (C.label y)))

end Vive.Core.Native.MappedC.Owners.Groups
