-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Composition.Frames
import ViveProofs.Arithmetic.Conversion.Model

/-!
# Symbolic frames of nested calls

The physical frame relation is preserved by ordered argument
gathering, transfer into a callee, and result restoration on the
chosen continuation. The proof follows the original argument
indices, including repeated positions. `Parked` relates every
saved symbolic caller to its actual Reference continuation.
-/

namespace ViveProofs.Arithmetic.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Vive.IEEE (Precision Raw)
open FrameOccupancy.Composition (Inputs Shaped layout)
open Vive.Compiler.Correspondence.Lexical (Term Test)
open Floating (word_exact)

variable {vars : Vive.Compiler.Correspondence.Lexical.Inputs} {tbl : Table} {slots : Slots} {i : Nat}
open FrameOccupancy.Composition (gather)

private theorem get_join (a : Array (Option α)) (i : Nat) : a[i]! = a[i]?.join := by
  rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
  cases a[i]? <;> rfl

theorem Model.slot (h : Model vars tbl slots relation) (found : tbl[i]! = some x) : relation x slots[i]! := by
  rw [get_join] at found ⊢
  exact h.value _ _ found

theorem Model.clear (h : Model vars tbl slots relation) (i : Nat) : Model vars (tbl.set! i none) (slots.set! i none) relation :=
  h.replace i none none (by simp)

theorem Model.move (h : Model vars tbl slots relation) (xs : List Nat) :
    Model vars (xs.foldl (fun t i => t.set! i none) tbl) (moveArgs slots xs) relation := by
  induction xs generalizing tbl slots with
  | nil => exact h
  | cons i _ ih => exact ih (h.clear i)

theorem Model.gathered (h : Model vars tbl slots relation) (xs : List Nat) :
    Model vars (CallSlots.gather tbl xs) (gather slots xs) relation := by
  rw [← CallSlots.gather_eq]
  refine ⟨by simp [gather], fun j x hit => ?_⟩
  simp only [Table.get, gather, List.getElem?_toArray, List.getElem?_map] at hit ⊢
  cases at_ : xs[j]? with
  | none => simp [at_] at hit
  | some i =>
    rw [at_] at hit
    exact h.slot hit

private theorem Model.extend (h : Model vars tbl slots relation) (extra : Slots) (count : extra.size = n) :
    Model vars (tbl ++ Array.replicate n none) (slots ++ extra) relation := by
  refine ⟨by simp [h.size, count], fun i x hit => ?_⟩
  unfold Table.get at hit
  by_cases idx : i < tbl.size
  · rw [Array.getElem?_append_left idx] at hit
    rw [Array.getElem?_append_left (h.size ▸ idx)]
    exact h.value _ _ hit
  · rw [Array.getElem?_append_right (by omega), Array.getElem?_replicate] at hit
    split at hit <;> contradiction

theorem Model.child (h : Model vars tbl slots relation) (xs : List Nat) (q : CheckedProc) :
    Model vars (entered tbl q xs) (entrySlots q (gather slots xs)) relation := by
  unfold entered entrySlots
  apply (h.gathered xs).extend
  simp

theorem Model.restore (h : Model vars tbl slots relation) (returned : Model vars b t relation) (xs : List Nat) :
    Model vars (CallSlots.restore tbl xs b) (restoreArgs slots xs t) relation := by
  have all (writes : List (Nat × Nat)) : Model vars (writes.foldl (fun s (i,j) => s.set! i b[j]!) tbl)
      (writes.foldl (fun s (i,j) => s.set! i t[j]!) slots) relation := by
    induction writes generalizing tbl slots with
    | nil => exact h
    | cons pair _ ih =>
      obtain ⟨i, j⟩ := pair
      exact ih (h.replace i _ _ (fun _ h => returned.slot h))
  rw [← CallSlots.restore_eq]
  exact all xs.zipIdx

inductive Suspended (vars : Vive.Compiler.Correspondence.Lexical.Inputs) (relation : Relation) : List Pending → List Machine.Continuation → Prop where
  | nil : Suspended vars relation [] []
  | cons (ok : Model vars saved live relation) (tail : Suspended vars relation stack ks) :
      Suspended vars relation (⟨q,saved,xs,y,z⟩ :: stack) (⟨⟨q,pc,live⟩,xs,[],y,z⟩ :: ks)

abbrev Parked (vars : Vive.Compiler.Correspondence.Lexical.Inputs) := Suspended vars (fixed vars)

theorem enter_call {q child : CheckedProc} {pc : Nat}
    (site : q.code[pc]? = some (.step (.call name ts xs []) y z)) (found : p.findProc? name = some child)
    (ordinary : child.decl.nativeLeaf.isNone) :
    Machine.advance p policy ⟨q,pc,slots⟩ stack m =
      .ok (.next (Machine.frame child (gather slots xs)) (⟨⟨q,pc,moveArgs slots xs⟩,xs,[],y,z⟩ :: stack) m) := by
  have prep : prepareCall slots xs [] = .ok (some (gather slots xs, [])) := rfl
  have local_ := Option.isNone_iff_eq_none.mp ordinary
  simp only [Machine.advance, site, prep, Machine.findProc, found, local_,
    Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]

end ViveProofs.Arithmetic.Conversion
