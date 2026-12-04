-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Models

/-! Preparation allocates the cells of each signature. Interning can
    share a declared type. Every omitted annotation gets a distinct
    original root, so it can be assigned independently of all others. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

def raw (s : Store) (i : Var) := (cell s.forest.nodes i).type

structure Frame (s : Store) : Prop where
  valid : Valid s
  roots : ∀ i, Fixed s.forest.nodes i

theorem empty_frame : Frame {} := ⟨represents_empty.valid, fun _ => by simp [Fixed, parent, cell, empty]⟩

theorem Frame.read (h : Frame s) (i : Var) : (s.typeOf i).1 = raw s i := by
  simp only [Store.typeOf, Store.root, raw]
  have f := (s.forest.find i).trace
  rw [f.types, f.source.unique (.root (h.roots i))]

theorem Frame.assignments (h : Frame s) (σ : Assignment) :
    Model s σ ↔ ∀ i t, raw s i = some t → σ i = t := by
  exact ⟨fun fit i _ => fit.typed (h.roots i), fun facts =>
    ⟨fun {i} _ path => congrArg σ (path.unique (.root (h.roots i))).symm, fun _ => facts _ _⟩⟩

structure Extends (s t : Store) : Prop where
  size : s.size ≤ t.size
  previous : ∀ i < s.size, raw t i = raw s i

theorem Extends.refl (s : Store) : Extends s s := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Extends.then (a : Extends s t) (b : Extends t u) : Extends s u :=
  ⟨Nat.le_trans a.size b.size, fun i hi => (b.previous i (Nat.lt_of_lt_of_le hi a.size)).trans (a.previous i hi)⟩

def Allocated (s : Store) (xs : List Var) := ∀ i ∈ xs, i < s.size
def Distinct (s : Store) (xs : List Var) := xs.Pairwise (fun i j => raw s i = none → i ≠ j)

theorem Allocated.grow (h : Allocated s xs) (k : Extends s t) : Allocated t xs :=
  fun i mem => Nat.lt_of_lt_of_le (h i mem) k.size

theorem Distinct.grow (h : Distinct s xs) (bound : Allocated s xs) (k : Extends s t) : Distinct t xs :=
  List.Pairwise.imp_of_mem (fun {i} _ mem _ neq hole => neq ((k.previous i (bound _ mem)).symm.trans hole)) h

structure Segment (s t : Store) (xs : List Var) : Prop where
  frame : Frame t
  extends_ : Extends s t
  allocated : Allocated t xs
  fresh : ∀ i ∈ xs, raw t i = none → s.size ≤ i
  distinct : Distinct t xs
  covers : ∀ i, s.size ≤ i → i < t.size → i ∈ xs

theorem Segment.empty (h : Frame s) : Segment s s [] :=
  ⟨h, .refl _, by simp [Allocated], by simp, by simp [Distinct], by omega⟩

theorem Segment.append (h : Segment s t xs) (k : Segment t u ys) : Segment s u (xs ++ ys) := by
  have covers (i) (lo : s.size ≤ i) (hi : i < u.size) : i ∈ xs ++ ys := by
    by_cases left : i < t.size
    · exact List.mem_append_left _ (h.covers i lo left)
    · exact List.mem_append_right _ (k.covers i (by omega) hi)
  refine ⟨k.frame, h.extends_.then k.extends_, ?_, ?_, ?_, covers⟩
  · intro i mem
    exact (List.mem_append.mp mem).elim ((h.allocated.grow k.extends_) i) (k.allocated i)
  · intro i mem hole
    rcases List.mem_append.mp mem with left | right
    · exact h.fresh i left ((k.extends_.previous _ (h.allocated _ left)).symm.trans hole)
    · exact Nat.le_trans h.extends_.size (k.fresh i right hole)
  refine List.pairwise_append.mpr ⟨h.distinct.grow h.allocated k.extends_, k.distinct, ?_⟩
  rintro i left _ right hole rfl
  exact Nat.not_le_of_gt (h.allocated i left) (k.fresh i right hole)

private theorem roots_push (h : Frame s) (ty : Option Ty) (i : Var) : Fixed (s.forest.push ty).nodes i := by
  simp only [Fixed, parent, Forest.push, cell_push]
  split
  · assumption
  · exact h.roots i

private theorem new_root (f : Forest) (ty : Option Ty) : (cell (f.push ty).nodes f.nodes.size).type = ty := by
  simp [Forest.push, cell_push]

private theorem previous (f : Forest) (ty : Option Ty) (i : Var) (hi : i < f.nodes.size) :
    cell (f.push ty).nodes i = cell f.nodes i := by
  simp [Forest.push, cell_push, Nat.ne_of_gt hi]

/-- One production allocation, including reuse of the cached cell
    for an annotated type. -/
theorem Frame.fresh (h : Frame s) (ty : Option Ty) :
    let p := s.fresh ty
    Segment s p.2 [p.1] ∧ raw p.2 p.1 = ty := by
  have info := (represents_model h.valid).fresh ty
  let p := s.fresh ty
  change Segment s p.2 [p.1] ∧ raw p.2 p.1 = ty
  have valid : Valid p.2 := info.2.2.2.valid
  have cases_ : (p.2.forest = s.forest.push ty ∧ p.1 = s.size) ∨
      (p.2 = s ∧ ∃ t, ty = some t ∧ s.concrete[t]? = some p.1) := by
    cases ty with
    | none => exact .inl ⟨rfl, rfl⟩
    | some t =>
      cases found : s.concrete[t]? with
      | none => exact .inl (by simp [p, Store.fresh, found, Store.size])
      | some i => exact .inr (by simp [p, Store.fresh, found])
  have bound : Allocated p.2 [p.1] := by simpa [Allocated] using info.1
  have distinct : Distinct p.2 [p.1] := by simp [Distinct]
  rcases cases_ with ⟨push, next⟩ | ⟨same, t, annotation, interned⟩
  · have roots : ∀ i, Fixed p.2.forest.nodes i := by rw [push]; exact roots_push h ty
    have old (i) (hi : i < s.size) : raw p.2 i = raw s i := by
      unfold raw
      rw [push, previous _ _ _ hi]
    have own : raw p.2 p.1 = ty := by unfold raw; rw [push, next]; exact new_root ..
    have size : p.2.size = s.size + 1 := by simp [Store.size,push,Forest.push]
    exact ⟨⟨⟨valid, roots⟩, ⟨info.2.1, old⟩, bound, by simp [next], distinct, by
      intro i lo hi
      rw [List.mem_singleton,next]
      omega⟩,own⟩
  · have frame : Frame p.2 := by rw [same]; exact h
    have ext : Extends s p.2 := by rw [same]; exact .refl s
    have own : raw p.2 p.1 = some t := by
      rw [same, ← h.read, (represents_model h.valid).typeOf]
      exact (h.valid.interned interned).2
    exact ⟨⟨frame, ext, bound, by simp [own], distinct,by rw [same]; omega⟩, own.trans annotation.symm⟩

end ViveProofs.Inference.Headers
