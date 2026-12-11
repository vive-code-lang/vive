-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Derivation

/-! Each canonicalized compact column decodes to the normalized incoming value on every edge. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
abbrev Rows := List (Edge × Value)

private theorem exceptions (rows : List α) (edge : α → Edge) (value : α → Value) :
    (e,w) ∈ Parameter.exceptions base rows edge value ↔
      w ≠ base ∧ ∃ row, edge row = e ∧ row ∈ rows ∧ value row = w := by
  unfold Parameter.exceptions
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨row,mem,eq⟩
    dsimp only at eq
    split at eq <;> try contradiction
    rename_i neq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact ⟨by simpa using neq,row,rfl,mem,rfl⟩
  · rintro ⟨neq,row,rfl,mem,rfl⟩
    exact ⟨row,mem,by simp [neq]⟩

private theorem value {p : Parameter} (large : ¬ p.arity ≤ 2) :
    p.onEdge e = (p.overrides[e]?).getD p.common := by
  simp [Parameter.onEdge,large,Std.HashMap.getD_eq_getD_getElem?]

theorem differences_iff (p : Parameter) (large : ¬ p.arity ≤ 2) (norm : Value → Value) :
    (e,w) ∈ Parameter.exceptions (norm p.common) p.overrides.toList Prod.fst (norm ∘ Prod.snd) ↔
      w ≠ norm p.common ∧ w = norm (p.onEdge e) := by
  rw [exceptions,value large]
  simp only [Prod.exists,Std.HashMap.mem_toList_iff_getElem?_eq_some,Function.comp_apply]
  cases hit : p.overrides[e]? <;> simp [hit,eq_comm]

theorem patches (p : Parameter) (large : ¬ p.arity ≤ 2) (norm : Value → Value) (mem : e ∈ p.edges) :
    (e,w) ∈ (p.column norm).overrides ↔ w ≠ (p.column norm).common ∧ w = norm (p.onEdge e) := by
  simp only [Parameter.column,if_neg large,List.mem_mergeSort]
  split
  · rename_i match_
    rw [eq_of_beq match_]
    exact differences_iff p large norm
  rw [exceptions]
  simp [mem,eq_comm]

def decode (key : Parameter.Column) (edge : Edge) := (key.overrides.lookup edge).getD key.common

theorem member {rows : Rows} (hit : rows.lookup e = some v) : (e,v) ∈ rows := by
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  rw [eq]
  exact List.mem_append_right a List.mem_cons_self

theorem decodes (p : Parameter) (large : ¬ p.arity ≤ 2) (norm : Value → Value) (mem : e ∈ p.edges) :
    decode (p.column norm) e = norm (p.onEdge e) := by
  unfold decode
  cases h : (p.column norm).overrides.lookup e
  · by_cases eq : norm (p.onEdge e) = (p.column norm).common
    · exact eq.symm
    have pair := (patches p large norm mem).mpr ⟨eq,rfl⟩
    have no := List.lookup_eq_none_iff.mp h _ pair
    simp at no
  exact ((patches p large norm mem).mp (member h)).2

end ViveProofs.Optimization.Naming.Dynamic
