-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Parameters.Compression

namespace ViveProofs.Optimization.Parameters
open Vive.Core SSA

structure Stored (base : SSA.Value) (rows : List Row) (t : Table) : Prop where
  distinct : t.1.Nodup
  indexed : ∀ x, t.2.2.contains x ↔ x ∈ t.1
  inputs : ∀ x, x ∈ t.1 ↔ x ∈ rows.map Prod.snd
  source : ∀ (e : Edge) v, t.2.1[e]? = some v → (e,v) ∈ rows
  common : ∀ e v, (e,v) ∈ rows → t.2.1[e]? = none → v = base

private theorem Stored.empty : Stored c [] blank := by
  constructor <;> simp [blank]

private theorem Stored.step (h : Stored c rows t) (r : Row) : Stored c (rows ++ [r]) (update c t r) := by
  classical
  obtain ⟨e,v⟩ := r
  have seen := h.indexed v
  have left (x : SSA.Value) : x ∈ (update c t (e,v)).1 ↔ x = v ∨ x ∈ t.1 := by
    simp only [update]
    split
    · exact ⟨Or.inr,fun m => m.elim (fun eq => eq ▸ seen.mp (by assumption)) id⟩
    · simp
  have put (edge : Edge) : (update c t (e,v)).2.1[edge]? = if v ≠ c ∧ e = edge then some v else t.2.1[edge]? := by
    by_cases eq : v = c <;> simp [update,eq,Std.HashMap.getElem?_insert]
  constructor
  · simp only [update]
    split
    · exact h.distinct
    · exact List.nodup_cons.mpr ⟨fun m => absurd (seen.mpr m) (by assumption),h.distinct⟩
  · intro x
    simp only [update]
    split
    · exact h.indexed x
    · rw [Std.HashSet.contains_insert,Bool.or_eq_true,beq_iff_eq,h.indexed,List.mem_cons]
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
    Stored c (prev ++ rows) (rows.foldl (update c) t) := by
  induction rows generalizing prev t with
  | nil => simpa using before
  | cons x xs ih => simpa [List.append_assoc] using ih (before.step x)

theorem store (rows : List Row) (common : SSA.Value) : Stored common rows (rows.foldl (update common) blank) :=
  Stored.empty.read rows

theorem Stored.lookup (h : Stored c rows t) (reached : (e,v) ∈ rows) : (e,t.2.1.getD e c) ∈ rows := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases found : t.2.1[e]? with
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
