-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Catalog

/-! A declaration name and its zero-based parameter position identify
    a source input. Its result follows the parameters. These addresses
    make assignments independent of allocation order. Open addresses
    never share an initial cell. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

abbrev Address := String × Nat
abbrev Family := Address → Ty

def annotations (p : Plan) := p.inputs.map (·.2.1) ++ [p.result]

def slot (plans : Index) (a : Address) : Option (Option Ty) :=
  (plans a.1).bind fun p => (annotations p)[a.2]?

def reference (q : Problem) (a : Address) : Option Var :=
  q.signatures[a.1]?.bind fun sig => (refs sig)[a.2]?

theorem annotations_layout (s : Store) (sig : Signature) :
    annotations (layout s sig) = (refs sig).map (raw s) := by
  simp [annotations, layout, refs, vars, describe, List.map_map, Function.comp_def]

theorem slot_reference (q : Problem) (a : Address) :
    slot (index q) a = (reference q a).map (raw q.store) := by
  unfold slot index reference
  cases q.signatures[a.1]? <;> simp [annotations_layout]

theorem Catalog.slot_bound (h : Catalog q) (hit : reference q a = some i) : i < q.store.size := by
  unfold reference at hit
  obtain ⟨sig, found, here⟩ := Option.bind_eq_some.mp hit
  exact h.bounded _ _ found i (List.mem_of_getElem? here)

theorem Distinct.position {i j : Nat} (h : Distinct s xs) (a : xs[i]? = some v) (b : xs[j]? = some v)
    (hole : raw s v = none) : i = j := by
  obtain ⟨hi, a⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨hj, b⟩ := List.getElem?_eq_some_iff.mp b
  have apart := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have clash := apart i j hi hj lt
    rw [a, b] at clash
    exact (clash hole rfl).elim
  · exact eq
  · have clash := apart j i hj hi gt
    rw [a, b] at clash
    exact (clash hole rfl).elim

theorem Catalog.unique (h : Catalog q) (a : reference q x = some i) (b : reference q y = some i)
    (hole : raw q.store i = none) : x = y := by
  obtain ⟨k, n⟩ := x
  obtain ⟨j, m⟩ := y
  unfold reference at a b
  obtain ⟨f, left, r⟩ := Option.bind_eq_some.mp a
  obtain ⟨g, right, t⟩ := Option.bind_eq_some.mp b
  by_cases same : k = j
  · subst j
    cases Option.some.inj (left.symm.trans right)
    have eq : n = m := (h.distinct _ _ left).position r t hole
    rw [eq]
  · exact ((h.separate _ _ same _ _ left right) i hole (List.mem_of_getElem? r) (List.mem_of_getElem? t)).elim

def Respects (plans : Index) (ρ : Family) := ∀ a ty, slot plans a = some (some ty) → ρ a = ty

def Realizes (q : Problem) (σ : Assignment) (ρ : Family) :=
  ∀ a i, reference q a = some i → σ i = ρ a

def project (q : Problem) (σ : Assignment) : Family := fun a => σ ((reference q a).getD 0)

theorem projection (q : Problem) (σ : Assignment) : Realizes q σ (project q σ) := by
  intro a i slot
  simp [project, slot]

theorem Realizes.respects (map : Realizes q σ ρ) (frame : Frame q.store) (model : Model q.store σ) :
    Respects (index q) ρ := by
  intro a t known
  rw [slot_reference] at known
  obtain ⟨i, ref, raw⟩ := Option.map_eq_some.mp known
  rw [← map a i ref]
  exact model.typed (frame.roots i) raw

/-- Every assignment to source positions respecting the annotations
    has a representative in the actual freshly prepared store. -/
theorem Catalog.realize (h : Catalog q) (fam : Respects (index q) ρ) :
    ∃ σ, Model q.store σ ∧ Realizes q σ ρ := by
  classical
  let free (i : Var) := if hit : ∃ a, reference q a = some i then ρ hit.choose else Ty.rawWord
  let σ (i : Var) := (raw q.store i).getD (free i)
  refine ⟨σ, (h.frame.assignments σ).mpr (by intro i t ht; simp [σ, ht]), ?_⟩
  intro a i hit
  cases init : raw q.store i with
  | some t =>
    have eq := fam a t (by simp [slot_reference, hit, init])
    simp [σ, init, eq]
  | none =>
    have e : ∃ a, reference q a = some i := ⟨a, hit⟩
    have eq : e.choose = a := h.unique e.choose_spec hit init
    simp only [σ, init, Option.getD_none, free, dif_pos e, eq]

end ViveProofs.Inference.Headers
