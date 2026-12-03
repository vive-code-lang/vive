-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Numbering

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

structure Legal (xs : List Entry) : Prop where
  keys : (xs.map Prod.fst).Nodup
  values : (xs.map Prod.snd).Nodup
  bounds : ∀ x ∈ xs, Grammar.Lexical.Name x.1 ∧ x.2 < 2^64

private theorem add_unique {xs : List α} {x : α} (unique : xs.Nodup) (fresh : x ∉ xs) :
    (xs ++ [x]).Nodup := by
  refine List.pairwise_append.mpr ⟨unique,by simp,?_⟩
  intro a mem b single eq
  cases List.mem_singleton.mp single
  exact fresh (eq ▸ mem)

theorem Legal.append (input : Legal xs) (fresh : Fresh xs k i) : Legal (xs ++ [(k,i)]) := by
  obtain ⟨valid,key,size,value⟩ := fresh
  refine ⟨by simpa using add_unique input.keys key, by simpa using add_unique input.values value, ?_⟩
  intro x mem
  rcases List.mem_append.mp mem with old | new
  · exact input.bounds x old
  · cases List.mem_singleton.mp new
    exact ⟨valid,size⟩

theorem Reads.legal (h : Reads xs n raw ys m) (start : Legal xs) : Legal ys := by
  induction h with
  | done => exact start
  | member _ fresh _ ih => exact ih (start.append fresh)

/-- Exact correspondence of ordered member list and name index. -/
structure Indexed (byName : Std.HashMap String Nat) (xs : List Entry) : Prop where
  legal : Legal xs
  get : ∀ k i, byName[k]? = some i ↔ (k,i) ∈ xs

theorem Indexed.empty : Indexed {} [] :=
  ⟨⟨by simp, by simp, by simp⟩,by simp⟩

theorem Indexed.member (h : Indexed m xs) (k : String) : k ∈ m ↔ k ∈ xs.map Prod.fst := by
  rw [Std.HashMap.mem_iff_contains, Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
  simp only [h.get,List.mem_map]
  constructor
  · rintro ⟨i,mem⟩
    exact ⟨(k,i),mem,rfl⟩
  · rintro ⟨⟨_,i⟩,mem,rfl⟩
    exact ⟨i,mem⟩

theorem Indexed.insert (h : Indexed m xs) (fresh : Fresh xs k i) :
    Indexed (m.insert k i) (xs ++ [(k,i)]) := by
  have new : k ∉ m := fun hk => fresh.2.1 ((h.member _).mp hk)
  refine ⟨h.legal.append fresh, ?_⟩
  intro key val
  rw [Std.HashMap.getElem?_insert, List.mem_append, ← h.get]
  by_cases same : k = key
  · subst key
    simp [Std.HashMap.getElem?_eq_none new,eq_comm]
  · simp [same,Ne.symm same]

end ViveProofs.Codes
