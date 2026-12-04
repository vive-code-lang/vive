-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.KeySort.Rows

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

def pair (k : Value) := Value.record [k,.record []]

abbrev KeySpec := Value → Memory → Option Value → Memory → Prop

def Sound (spec : KeySpec) (project : StructuralKeys.Plan) := ∀ x m k t, spec x m (some k) t → project.Ready k

def Ready (plan : StructuralKeys.Plan) (keys : Storage) :=
  ∀ i, i < keys.size → ∃ k, contents keys i = pair k ∧ plan.Ready k

theorem before_push {xs : Storage} (prior : i < xs.size) : contents (xs.push val) i = contents xs i := by
  simp [contents,Array.getElem?_push,prior,Nat.ne_of_lt prior]

theorem Ready.empty : Ready plan #[] := by intro k h; simp at h

theorem Ready.push (ready : Ready plan keys) (new_ : plan.Ready k) : Ready plan (keys.push (pair k)) := by
  intro i limit
  simp only [Array.size_push] at limit
  by_cases h : i < keys.size
  · rw [before_push h]; exact ready i h
  · have eq : i = keys.size := by omega
    subst i
    exact ⟨k,by simp [contents],new_⟩

theorem Ready.suitable (ready : Ready plan keys) (idx : i < keys.size) : KeySort.suitable plan (contents keys i) := by
  obtain ⟨k,eq,valid⟩ := ready i idx
  rw [eq]
  exact ⟨⟨_,rfl,rfl⟩,valid⟩

/-- A complete projection history calls the method once per resident
    in source order, stopping at the first refusal. The method can
    change memory, for example by allocating the next key. -/
inductive Reads (w : Window) (spec : KeySpec) : Storage → Memory → Bool → Storage → Memory → Prop where
  | done (full : xs.size = w.n) : Reads w spec xs m true xs m
  | declined (room : xs.size < w.n) (call : spec (w.read w.initial xs.size) m none after) :
      Reads w spec xs m false xs after
  | next (room : xs.size < w.n) (call : spec (w.read w.initial xs.size) m (some k) next_)
      (more : Reads w spec (xs.push (pair k)) next_ ok ys after) : Reads w spec xs m ok ys after

namespace Reads

theorem size (h : Reads w spec xs m ok ys after) : xs.size ≤ ys.size ∧ ys.size ≤ w.n ∧ (ok = true ↔ ys.size = w.n) := by
  induction h with
  | done full => simp [full]
  | declined room _ => simp [Nat.le_of_lt room,Nat.ne_of_lt room]
  | next _ _ _ ih => exact ⟨by simp only [Array.size_push] at ih; omega,ih.2⟩

theorem ready (h : Reads w spec xs m ok ys after) (sound : Sound spec plan) (initial : Ready plan xs) : Ready plan ys := by
  induction h with
  | done | declined => exact initial
  | next _ step _ ih => exact ih (initial.push (sound _ _ _ _ step))

theorem previous (h : Reads w spec xs m ok ys after) (keep : i < xs.size) : contents ys i = contents xs i := by
  induction h with
  | done | declined => rfl
  | next _ _ _ ih =>
    rw [ih (by simp only [Array.size_push]; omega)]
    exact before_push keep

theorem calls (h : Reads w spec xs m ok ys after) (fresh : xs.size ≤ i) (hit : i < ys.size) :
    ∃ before next_, spec (w.read w.initial i) before (some (KeySort.key (contents ys i))) next_ := by
  induction h with
  | done | declined => omega
  | @next m k next_ ok ys after xs room call more ih =>
    by_cases eq : xs.size = i
    · subst i
      have first := more.previous (i := xs.size) (by simp)
      rw [first,show contents (xs.push (pair k)) xs.size = pair k by simp [contents]]
      exact ⟨m,next_,call⟩
    · exact ih (by simp only [Array.size_push]; omega) hit

end Reads

end ViveProofs.Libraries.Resident.Cached
