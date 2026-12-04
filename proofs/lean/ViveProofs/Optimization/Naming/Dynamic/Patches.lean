-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.SSA.Derivation

/-! Each canonicalized compact column decodes to the normalized incoming value on every edge. -/
namespace ViveProofs.Optimization.Naming.Dynamic
open Vive.Core SSA SSA.Builder
abbrev Rows := List (Edge × Value)

private theorem collect {xs : Rows} {norm : Value → Value} {base : Value} {stored : σ → Rows}
    {step : Edge × Value → σ → Id (ForInStep σ)} (s : σ)
    (one : ∀ e v t, ∃ u, step (e,v) t = .yield u ∧
      stored u = if norm v = base then stored t else (e,norm v) :: stored t) :
    (k,w) ∈ stored (forIn xs s step) ↔ (k,w) ∈ stored s ∨ (w ≠ base ∧ ∃ v, (k,v) ∈ xs ∧ norm v = w) := by
  induction xs generalizing s with
  | nil => simp
  | cons pair rest ih =>
    obtain ⟨e,v⟩ := pair
    obtain ⟨t,eq,formula⟩ := one e v s
    rw [List.forIn_cons,eq,Id.bind_eq]
    change (k,w) ∈ stored (forIn rest t step) ↔ _
    rw [ih,formula]
    by_cases a : k = e <;> by_cases b : w = norm v <;> by_cases c : norm v = base <;>
      simp_all [or_and_right,exists_or,eq_comm]

theorem differences (p : Parameter) (norm : Value → Value) (base : Value) :
    (k,w) ∈ (p.differences norm base).2 ↔ w ≠ base ∧ ∃ v, p.overrides[k]? = some v ∧ norm v = w := by
  simp only [Parameter.differences,Id.run,Id.bind_eq,Id.pure_eq]
  rw [collect (stored:=MProd.fst) (norm:=norm) (base:=base)]
  · simp [Std.HashMap.mem_toList_iff_getElem?_eq_some]
  intro e v t
  dsimp only
  by_cases eq : norm v = base <;> simp only [bne_iff_ne,ne_eq,eq,not_true_eq_false,not_false_eq_true,if_true,if_false] <;>
    exact ⟨_,rfl,rfl⟩

private theorem value {p : Parameter} (large : ¬ p.arity ≤ 2) :
    p.onEdge e = (p.overrides[e]?).getD p.common := by
  simp [Parameter.onEdge,large,Std.HashMap.getD_eq_getD_getElem?]

theorem differences_iff (p : Parameter) (large : ¬ p.arity ≤ 2) (norm : Value → Value) :
    (e,w) ∈ (p.differences norm (norm p.common)).2 ↔ w ≠ norm p.common ∧ w = norm (p.onEdge e) := by
  rw [differences,value large]
  cases p.overrides[e]? <;> simp [eq_comm]

private theorem reselected {p : Parameter} (norm : Value → Value) (base : Value) (mem : e ∈ p.edges) :
    (e,w) ∈ p.edges.filterMap (fun e => let v := norm (p.onEdge e); if v == base then none else some (e,v)) ↔
      w ≠ base ∧ w = norm (p.onEdge e) := by
  constructor
  · intro h
    obtain ⟨k,_,eq⟩ := List.mem_filterMap.mp h
    dsimp only at eq
    split at eq <;> try contradiction
    rename_i neq
    cases eq
    exact ⟨by simpa using neq,rfl⟩
  rintro ⟨neq,rfl⟩
  exact List.mem_filterMap.mpr ⟨e,mem,by simp [neq]⟩

theorem patches (p : Parameter) (large : ¬ p.arity ≤ 2) (norm : Value → Value) (mem : e ∈ p.edges) :
    (e,w) ∈ (p.column norm).2.2 ↔ w ≠ (p.column norm).2.1 ∧ w = norm (p.onEdge e) := by
  simp only [Parameter.column,if_neg large,List.mem_mergeSort]
  split
  · rename_i match_
    rw [eq_of_beq match_]
    exact differences_iff p large norm
  exact reselected norm _ mem

def decode (key : Parameter.Column) (edge : Edge) := (key.2.2.lookup edge).getD key.2.1

theorem member {rows : Rows} (hit : rows.lookup e = some v) : (e,v) ∈ rows := by
  obtain ⟨a,b,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  rw [eq]
  exact List.mem_append_right a List.mem_cons_self

theorem decodes (p : Parameter) (large : ¬ p.arity ≤ 2) (norm : Value → Value) (mem : e ∈ p.edges) :
    decode (p.column norm) e = norm (p.onEdge e) := by
  unfold decode
  cases h : (p.column norm).2.2.lookup e
  · by_cases eq : norm (p.onEdge e) = (p.column norm).2.1
    · exact eq.symm
    have pair := (patches p large norm mem).mpr ⟨eq,rfl⟩
    have no := List.lookup_eq_none_iff.mp h _ pair
    simp at no
  exact ((patches p large norm mem).mp (member h)).2

end ViveProofs.Optimization.Naming.Dynamic
