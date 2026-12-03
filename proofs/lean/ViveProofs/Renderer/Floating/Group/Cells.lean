-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Group.Routes

/-!
# Per-object storage at mixed calls

`Carries` describes one indexed physical cell, including a live
word or IEEE representation if the Core slot holds one. A
vacant slot can have any contents in its allocated C object.
The indexed form is equivalent to the variable-based relation
used by local mixed instructions at the same parsed declaration.
-/

namespace ViveProofs.Renderer.Floating.Group

open Vive.Core Reference Native
open Vive.C.Scalar (Store CType Cell)
open Native.FloatingC.Group (Member Bridge)
open FrameOccupancy.Composition (Shaped)
open Native.FloatingC.Workers (storage)

variable {p : Checked} {u : Vive.C.TranslationUnit} {f : Member p u} {b : Bridge p u}
variable {i : Nat} {s : Slots} {store : Store}

def Carries (ty : CType) (slot : Option (Option Value)) (object : Option Cell) :=
  ∃ bits, object = some ⟨ty,bits,true⟩ ∧ ∀ v n, slot = some (some v) → representation v = some n →
    ty = n.ty ∧ bits = some n.val

abbrev Stored (f : Member p u) (s : Slots) (store : Store) :=
  ∀ (i : Nat) v, f.worker.vars[i]? = some v → Carries v.ty s[i]? (store i)

theorem stored (obj : Objects f.worker f.worker.address store s) : Stored f s store := by
  intro i v hit
  have at_ := ids f i v hit
  obtain ⟨⟨ty, bits, writable⟩, cell, kind, ok⟩ := obj.allocated _ _ hit
  cases kind
  cases ok
  refine ⟨bits, at_ ▸ cell, ?_⟩
  intro x n val enc
  obtain ⟨a, b, addr, pos, kind, repr⟩ := obj.values i x n val enc
  cases Option.some.inj ((home hit).symm.trans addr)
  cases Option.some.inj (cell.symm.trans pos)
  exact ⟨kind, repr⟩

theorem objects (cells : Stored f s store) (size : s.size = f.worker.vars.length) :
    Objects f.worker f.worker.address store s := by
  refine ⟨(ids f).separate, ?_, ?_⟩
  · intro i v hit
    obtain ⟨bits, at_, _⟩ := cells _ _ hit
    rw [ids f _ _ hit]
    exact ⟨_, at_, rfl, rfl⟩
  · intro i v n slot enc
    have hit := getElem?_pos f.worker.vars i (size ▸ (Array.getElem?_eq_some_iff.mp slot).1)
    obtain ⟨_, cell, spec⟩ := cells _ _ hit
    have pos := (congrArg store (ids f _ _ hit)).trans cell
    obtain ⟨type_, repr⟩ := spec v n slot enc
    exact ⟨_, _, home hit, pos, type_, repr⟩

theorem encodable [Reference.Resources] (shape : Shaped rs (FrameOccupancy.Composition.layout rs t) v) (kind : storage t = some ty) :
    ∃ n, representation v = some n := by
  cases t <;> try contradiction
  all_goals cases shape; exact ⟨_,rfl⟩

end ViveProofs.Renderer.Floating.Group
