-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.OwnerDefaults.Producer.Expansion

namespace Vive.Compiler.Optimization.OwnerDefaults.Producer
open Core.Initialization

variable {seen : Seen} {p q : Site} {r w : Written}

def Indexed (seen : Seen) (n : Nat) := ∀ (p : Site) (w : Written), seen[p]? = some w → w.Normal n

theorem Indexed.insert (h : Indexed seen n) (valid : r.Normal n) : Indexed (seen.insert p r) n := by
  intro q w hit
  rw [Std.HashMap.getElem?_insert] at hit
  split at hit
  · cases Option.some.inj hit; exact valid
  · exact h _ _ hit

def Due (seen : Seen) (i : Nat) (p : Site) := ∃ w : Written, seen[p]? = some w ∧ ¬w.contains i

theorem Due.now (fresh : ¬r.contains i) : Due (seen.insert p r) i p :=
  ⟨r,by simp,fresh⟩

theorem Due.split (h : Due (seen.insert p r) i q) : Due seen i q ∨ (q = p ∧ ¬r.contains i) := by
  obtain ⟨w,hit,next⟩ := h
  rw [Std.HashMap.getElem?_insert] at hit
  split at hit
  · cases Option.some.inj hit; exact .inr ⟨(beq_iff_eq.mp (by assumption)).symm,next⟩
  · exact .inl ⟨_,hit,next⟩

theorem skipped (idx : Indexed seen n) (valid : w.Normal n) (skip : arriving seen[p]? w = none)
    (fresh : ¬w.contains i) : Due seen i p := by
  cases previous : seen[p]? with
  | none => simp [arriving,previous] at skip
  | some r =>
    simp [arriving,previous] at skip
    exact ⟨r,previous,fun hit => fresh (Written.absorbed (idx p _ previous) valid skip.symm hit)⟩

structure Merged (seen : Seen) (p : Site) (n : Nat) (w r : Written) : Prop where
  valid : r.Normal n
  fresh : ∀ i, ¬w.contains i → ¬r.contains i
  due : ∀ i, Due seen i p → ¬r.contains i

theorem merged (idx : Indexed seen n) (valid : w.Normal n) (hit : arriving seen[p]? w = some r) :
    Merged seen p n w r := by
  cases previous : seen[p]? with
  | none =>
    simp only [arriving,previous,Option.some.injEq] at hit
    subst r
    exact ⟨valid,fun _ h => h,by simp [Due,previous]⟩
  | some v =>
    simp only [arriving,previous] at hit
    split at hit <;> try contradiction
    cases Option.some.inj hit
    refine ⟨(idx _ _ previous).meet valid,fun _ new h => new ((Written.meet_has _ _ _).mp h).2,?_⟩
    rintro i ⟨old,lookup,fresh⟩ got
    cases Option.some.inj (lookup.symm.trans previous)
    exact fresh ((Written.meet_has _ _ _).mp got).1

theorem Merged.carry (m : Merged seen p n w r) (old : Due seen i q) : Due (seen.insert p r) i q := by
  by_cases hit : p = q
  · subst q; exact Due.now (m.due _ old)
  · simpa [Due,Std.HashMap.getElem?_insert,hit] using old

def outstanding (seen : Seen) (k : Nat) : List Site :=
  (seen.toList.filter (!·.2.contains k)).map Prod.fst

theorem outstanding_iff : p ∈ outstanding seen k ↔ Due seen k p := by
  simp [outstanding,Due,Std.HashMap.mem_toList_iff_getElem?_eq_some]

theorem Fresh.head {ps : Pending} (h : Fresh ((p,w) :: ps) k q) :
    (q = p ∧ ¬w.contains k) ∨ Fresh ps k q := by
  obtain ⟨r,mem,fresh⟩ := h
  rcases List.mem_cons.mp mem with eq|hit
  · cases eq; exact .inl ⟨rfl,fresh⟩
  · exact .inr ⟨_,hit,fresh⟩

theorem Fresh.left (h : Fresh xs k p) : Fresh (xs ++ ys) k p :=
  let ⟨w,mem,fresh⟩ := h
  ⟨w,List.mem_append_left _ mem,fresh⟩

theorem Fresh.right (h : Fresh xs k p) : Fresh (ys ++ xs) k p :=
  let ⟨w,mem,fresh⟩ := h
  ⟨w,List.mem_append_right _ mem,fresh⟩

end Vive.Compiler.Optimization.OwnerDefaults.Producer
