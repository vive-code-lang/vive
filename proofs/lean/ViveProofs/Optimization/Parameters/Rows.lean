-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Joins
import ViveProofs.Optimization.Parameters.Edges

namespace ViveProofs.Optimization.Parameters
open Vive.Core SSA
open Parameter (IncomingValues packed)
open Parameter.IncomingValues (add)

theorem small (two : arity ≤ 2) : Parameter.pack v es arity xs = ⟨v,es,arity,.vacant,{},xs.map Prod.snd⟩ := by
  simp [Parameter.pack,two]

theorem compressed (many : ¬arity ≤ 2) : ∃ common, Parameter.pack v es arity xs = packed v es arity common xs := by
  rw [Parameter.pack,if_neg many]
  exact ⟨_,rfl⟩

structure Stored (base : SSA.Value) (rows : List Row) (t : IncomingValues) : Prop where
  distinct : t.values.Nodup
  indexed : ∀ x, t.seen.contains x ↔ x ∈ t.values
  inputs : ∀ x, x ∈ t.values ↔ x ∈ rows.map Prod.snd
  source : ∀ (e : Edge) v, t.overrides[e]? = some v → (e,v) ∈ rows
  common : ∀ e v, (e,v) ∈ rows → t.overrides[e]? = none → v = base

private theorem Stored.empty : Stored c [] {} := by
  constructor <;> simp

private theorem Stored.step (h : Stored c rows t) (r : Row) : Stored c (rows ++ [r]) (add c t r) := by
  classical
  obtain ⟨e,v⟩ := r
  have seen := h.indexed v
  have left (x : SSA.Value) : x ∈ (add c t (e,v)).values ↔ x = v ∨ x ∈ t.values := by
    simp only [add,Std.HashSet.containsThenInsert_fst]
    split
    · exact ⟨Or.inr,fun m => m.elim (fun eq => eq ▸ seen.mp (by assumption)) id⟩
    · simp
  have put (edge : Edge) : (add c t (e,v)).overrides[edge]? = if v ≠ c ∧ e = edge then some v else t.overrides[edge]? := by
    by_cases eq : v = c <;> simp [add,eq,Std.HashMap.getElem?_insert]
  constructor
  · simp only [add,Std.HashSet.containsThenInsert_fst]
    split
    · exact h.distinct
    · exact List.nodup_cons.mpr ⟨fun m => absurd (seen.mpr m) (by assumption),h.distinct⟩
  · intro x
    rw [left]
    simp only [add,Std.HashSet.containsThenInsert_snd,Std.HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq,h.indexed]
    exact or_congr eq_comm Iff.rfl
  · intro x
    rw [left,h.inputs]
    simp [or_comm]
  · intro key slot hit
    rw [put] at hit
    split at hit
    · rename_i added_
      simp [←added_.2,←Option.some.inj hit]
    · exact List.mem_append_left _ (h.source _ _ hit)
  · intro key x mem none_
    rw [put] at none_
    split at none_
    · contradiction
    · rename_i no
      rcases List.mem_append.mp mem with old|fresh
      · exact h.common _ _ old none_
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp fresh)
        simpa using no

private theorem Stored.read (before : Stored c prev t) (rows : List Row) :
    Stored c (prev ++ rows) (rows.foldl (add c) t) := by
  induction rows generalizing prev t with
  | nil => simpa using before
  | cons x xs ih => simpa [List.append_assoc] using ih (before.step x)

theorem store (rows : List Row) (common : SSA.Value) : Stored common rows (rows.foldl (add common) {}) :=
  Stored.empty.read rows

theorem Stored.lookup (h : Stored c rows t) (reached : (e,v) ∈ rows) : (e,t.overrides.getD e c) ∈ rows := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases found : t.overrides[e]? with
  | none => exact h.common _ _ reached found ▸ reached
  | some val => exact h.source _ _ found

theorem inputs (rows : List Row) : v ∈ (Parameter.pack key es n rows).inputs ↔ v ∈ rows.map Prod.snd := by
  by_cases two : n ≤ 2
  · rw [small two]
  · obtain ⟨common,eq⟩ := compressed (v := key) (es := es) (xs := rows) two
    rw [eq,packed,List.mem_reverse]
    exact (store rows common).inputs _

theorem distinct (many : ¬n ≤ 2) : (Parameter.pack key es n rows).inputs.Nodup := by
  obtain ⟨common,eq⟩ := compressed (v := key) (es := es) (xs := rows) many
  rw [eq,packed]
  exact (List.reverse_perm _).nodup_iff.mpr (store rows common).distinct

end ViveProofs.Optimization.Parameters
