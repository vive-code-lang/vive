-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Owned.Exact.Failure

/-!
# The live slots at a potentially faulting request

A retained word or borrowed descriptor has no disposal effect.
At an actual call the inferred context also identifies slots
that are vacant. They contribute no value to the caller's
exceptional unwind, including slots declared with owning types
and temporary carriers reserved for subsequent invocations.
-/
namespace Vive.Compiler.Correspondence.Lexical.Owned.Exact

open Core Reference
open FrameOccupancy.Composition (Layout Shaped layout)

def inertLayout : Layout → Bool
  | .word | .octet | .fp _ | .text | .bytes | .span | .reference _ | .slice _ => true
  | _ => false

theorem layout_inert (shape : Shaped rs ty v) (accept : inertLayout ty) (m : Memory) : Reference.release v m = m := by
  cases shape <;> first | contradiction | simp [Reference.release]

def emptyPosition (notes : Typing.Notes) (q : CheckedProc) (pc i : Nat) :=
  let frame := (Typed.context notes q pc).frame
  if h : i < frame.size then
    let st := frame[i]
    !Typing.occupied st && decide (st ≠ .maybeScalar)
  else false

def inertSlot (g : Checked) (notes : Typing.Notes) (q : CheckedProc) (pc i : Nat) :=
  borrowedOrWord q i || emptyPosition notes q pc i || inertLayout (layout g.records ((Typing.env g q.decl notes.plan).ty i))

theorem Session.Reached.harmless {g : Checked} {ctx : Session g σ} (seen : Session.Reached ctx q pc s m h) (v : Value) (occupied : s[i]! = some v)
    (checked : inertSlot g ctx.notes q pc i) (mem : Memory) : Reference.release v mem = mem := by
  obtain ⟨_,typed⟩ := seen.active
  have at_ := typed.physical.slot i
  rcases Bool.or_eq_true_iff.mp checked with ok | shape
  · rcases Bool.or_eq_true_iff.mp ok with word | absent
    · apply seen.inert i v word _ mem
      rw [CallInventory.value_eq_join] at occupied
      simp only [liveAt,occupied]
    · simp only [emptyPosition] at absent
      split at absent <;> try contradiction
      rename_i inside
      obtain ⟨zero,no⟩ := Bool.and_eq_true_iff.mp absent
      rw [←getElem!_pos (Typed.context ctx.notes q pc).frame i inside] at zero no
      have same := at_.present (of_decide_eq_true no)
      rw [occupied] at same
      have live : Typing.occupied (Typed.context ctx.notes q pc).frame[i]! := same.symm
      rw [live] at zero
      contradiction
  · exact layout_inert (at_.typed _ occupied) shape mem

def inertSite (g : Checked) (notes : Typing.Notes) (names : Typing.Faults.Set) (q : CheckedProc) (pc : Nat) : Instr → Bool
  | .step (.call name _ cells _) .. =>
    !names.contains name || (List.range q.decl.slots.length).all (fun i => cells.contains i || inertSlot g notes q pc i)
  | _ => true

def InertContexts (p : Program) (g : Checked) (notes : Typing.Notes) :=
  let names := Typing.Faults.potential g
  ∀ q ∈ g.procs, (p.definition q.decl.name).isSome →
    q.code.toList.zipIdx.all (fun (ins,pc) => inertSite g notes names q pc ins) = true

instance : Decidable (InertContexts p g notes) := by unfold InertContexts; infer_instance

private theorem earlier (h : inertAt names q ins) : inertSite g notes names q pc ins := by
  unfold inertSite
  split <;> try rfl
  simp only [inertAt] at h
  rcases Bool.or_eq_true_iff.mp h with no | all
  · exact Bool.or_eq_true_iff.mpr (.inl no)
  apply Bool.or_eq_true_iff.mpr (.inr ?_)
  apply List.all_eq_true.mpr
  intro i mem
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all i mem) with moved | bare
  · exact Bool.or_eq_true_iff.mpr (.inl moved)
  · simp [inertSlot,bare]

theorem InertCallers.contexts (h : InertCallers p g) : InertContexts p g notes := by
  intro proc inside src
  apply List.all_eq_true.mpr
  rintro ⟨ins,pc⟩ hit
  have occur := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit)
  exact earlier (Array.all_eq_true'.mp (h proc inside src) ins (Array.mem_toList.mp occur))

end Vive.Compiler.Correspondence.Lexical.Owned.Exact
