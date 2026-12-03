-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Signature
import Vive.Core.Result

namespace ViveProofs.Signatures
open Lean Vive.Surface Vive.Surface.Package Vive.Surface.Driver

/-- Read an ordered sequence of candidate rows. A successful candidate
    contributes either one row or an explicitly skipped entry. -/
inductive Gathers (f : α → Except String (Option β)) : List α → List β → Prop where
  | nil : Gathers f [] []
  | cons (ok : f a = .ok row) (rest : Gathers f xs rows) :
      Gathers f (a :: xs) (row.toList ++ rows)

theorem Gathers.ready (h : Gathers f xs rows) (member : x ∈ xs) : ∃ v, f x = .ok v := by
  induction h with
  | nil => contradiction
  | cons ok _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨_,ok⟩
    · exact ih tail

theorem Gathers.mem (h : Gathers f xs rows) : r ∈ rows ↔ ∃ a ∈ xs, f a = .ok (some r) := by
  induction h with
  | nil => simp
  | @cons a row xs rows ok tail ih =>
    cases row <;> simp [ih, ok, or_and_right, exists_or, eq_comm]

theorem Gathers.of_ready (f : α → Except String (Option β)) (xs : List α)
    (ready : ∀ x ∈ xs, ∃ r, f x = .ok r) : ∃ rows, Gathers f xs rows := by
  induction xs with
  | nil => exact ⟨_, .nil⟩
  | cons x xs ih =>
    obtain ⟨_,ok⟩ := ready x List.mem_cons_self
    obtain ⟨_,tail⟩ := ih (fun y h => ready y (List.mem_cons_of_mem x h))
    exact ⟨_,.cons ok tail⟩

def collect (f : α → Except String (Option β)) (prior : Array β) (x : α) : Except String (Array β) := do
  match ← f x with
  | some row => return prior.push row
  | none => return prior

theorem collect_iff (f : α → Except String (Option β)) (xs : List α) (init out : Array β) :
    xs.foldlM (collect f) init = .ok out ↔ ∃ rows, Gathers f xs rows ∧ out.toList = init.toList ++ rows := by
  induction xs generalizing init with
  | nil =>
    constructor
    · intro ok; cases ok; exact ⟨[], .nil, by simp⟩
    · rintro ⟨_,hs,eq⟩
      cases hs
      have : out = init := by simpa using eq
      cases this
      rfl
  | cons a xs ih =>
    rw [List.foldlM_cons]
    constructor
    · intro ok
      obtain ⟨after,push,tail⟩ := Vive.Core.Result.bind_ok ok
      obtain ⟨row,hr,add⟩ := Vive.Core.Result.bind_ok push
      obtain ⟨rs,hs,eq⟩ := (ih after).mp tail
      refine ⟨_, .cons hr hs, ?_⟩
      cases row <;> cases add <;> simpa using eq
    · rintro ⟨_,hs,eq⟩
      cases hs with
      | @cons _ row _ rs hr tail =>
        simp only [collect, hr, bind, Except.bind]
        cases row with
        | none => exact (ih init).mpr ⟨_,tail,eq⟩
        | some r => exact (ih (init.push r)).mpr ⟨_,tail,by simpa using eq⟩

end ViveProofs.Signatures
