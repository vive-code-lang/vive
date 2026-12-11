-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.TreeMap.Lemmas
import Vive.Surface.Elaboration.PrivateInputs

/-! Private-input discovery may inspect a match arm or a destructuring
    before any caller fixes its aggregate type. Lexical selection still
    depends on the names in the pattern. A later scan can supply the
    type of that field. -/

namespace ViveProofs.Inference.Shadowing

open Vive.Surface Vive.Surface.Elaboration Unification PrivateInputs

abbrev Fields := List (Token × Nat)

/-- The last declaration of a name in a pattern. The discard token
    never introduces a binding. -/
def field (xs : Fields) (key : String) :=
  (xs.reverse.find? (fun p => p.1.text != "_" && p.1.text == key)).map Prod.snd

private theorem field_append (xs : Fields) (x : Token × Nat) (key : String) :
    field (xs ++ [x]) key = if x.1.text ≠ "_" ∧ x.1.text = key then some x.2 else field xs key := by
  by_cases skip : x.1.text = "_"
  · simp [field, List.find?_cons, skip]
  by_cases same : x.1.text = key
  · subst key
    simp [field, List.find?_cons, skip]
  · simp [field, List.find?_cons, skip, same]

def Name (typeAt : Nat → Option Ty) (before after : Scope) (key : String) : Option Nat → Prop
  | none => after.2[key]? = before.2[key]?
  | some i => ∃ v, after.2[key]? = some v ∧ before.1.nodes.size ≤ v ∧ v < after.1.nodes.size ∧
      cell after.1.nodes v = ⟨v,0,typeAt i⟩

structure Binds (typeAt : Nat → Option Ty) (before after : Scope) (xs : Fields) : Prop where
  length : before.1.nodes.size ≤ after.1.nodes.size
  prior : ∀ i < before.1.nodes.size, cell after.1.nodes i = cell before.1.nodes i
  visible : ∀ key, Name typeAt before after key (field xs key)

private theorem cell_prior (f : Forest) (v : Option Ty) (hi : i < f.nodes.size) :
    cell (f.push v).nodes i = cell f.nodes i := by
  simp [Forest.push, cell_push, Ne.symm (Nat.ne_of_lt hi)]

private theorem new_cell (f : Forest) (v : Option Ty) :
    cell (f.push v).nodes f.nodes.size = ⟨f.nodes.size,0,v⟩ := by
  simp [Forest.push, cell]

private theorem Binds.next (h : Binds typeAt before state xs) (item : Token × Nat) :
    Binds typeAt before (declare typeAt state item) (xs ++ [item]) := by
  by_cases skip : item.1.text = "_"
  · simp only [declare, beq_iff_eq, skip, ↓reduceIte]
    exact ⟨h.length, h.prior, fun k => by simpa [field_append, skip] using h.visible k⟩
  simp only [declare, beq_iff_eq, skip, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Forest.push, Array.size_push]
    exact Nat.le_succ_of_le h.length
  · intro i hi
    exact (cell_prior _ _ (Nat.lt_of_lt_of_le hi h.length)).trans (h.prior _ hi)
  intro key
  rw [field_append]
  by_cases same : item.1.text = key
  · rw [if_pos ⟨skip, same⟩]
    exact ⟨state.1.nodes.size, by simp [same], h.length, by simp [Forest.push], new_cell ..⟩
  rw [if_neg (fun b => same b.2)]
  have found := h.visible key
  cases place : field xs key with
  | none =>
    rw [place] at found
    simpa [Name, Std.TreeMap.getElem?_insert, same] using found
  | some idx =>
    rw [place] at found
    obtain ⟨v, hit, lo, hi, fixed⟩ := found
    exact ⟨v, by simp [Std.TreeMap.getElem?_insert, same, hit], lo,
      by simp only [Forest.push, Array.size_push]; exact Nat.lt_succ_of_lt hi, (cell_prior _ _ hi).trans fixed⟩

private theorem bindings (typeAt : Nat → Option Ty) (state : Scope) (xs : Fields) :
    Binds typeAt state (xs.foldl (declare typeAt) state) xs := by
  have last (ys : Fields) : Binds typeAt state (ys.reverse.foldl (declare typeAt) state) ys.reverse := by
    induction ys with
    | nil => exact ⟨Nat.le_refl _, fun _ _ => rfl, fun _ => rfl⟩
    | cons x _ ih => simpa [List.foldl_append] using ih.next x
  simpa using last xs.reverse

/-- Both match payloads and unpacked fields use this production helper.
    Every visible name in the pattern refers to a fresh cell at its field
    type. The old cells and the other names survive the declaration. -/
theorem binds_fields (names : Array Token) (typeAt : Nat → Option Ty) (state : Scope) :
    Binds typeAt state (bindFields names typeAt state) names.toList.zipIdx := by
  unfold bindFields
  have done := bindings typeAt state names.zipIdx.toList
  rw [Array.foldl_toList, Array.toList_zipIdx] at done
  exact done

/-- The forest lookup used by the first scan observes the field's own
    type, including an unknown type when the aggregate is unresolved. -/
theorem observed_field (state : Scope) (names : Array Token) (typeAt : Nat → Option Ty)
    (named : field names.toList.zipIdx key = some i) :
    let next := bindFields names typeAt state
    ∃ v, next.2[key]? = some v ∧ state.1.nodes.size ≤ v ∧
      (let result := next.1.find v; (cell result.forest.nodes result.index).type) = typeAt i := by
  let next := bindFields names typeAt state
  have h := (binds_fields names typeAt state).visible key
  rw [named] at h
  obtain ⟨v, found, fresh, _, info⟩ := h
  refine ⟨v, found, fresh, ?_⟩
  have fixed : Fixed next.1.nodes v := congrArg Variable.parent info
  let trace := (next.1.find v).trace
  have same := trace.source.unique (.root fixed)
  dsimp only
  rw [trace.types, same, info]

end ViveProofs.Inference.Shadowing
