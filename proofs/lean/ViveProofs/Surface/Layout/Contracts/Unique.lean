-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Surface.Layout.Contracts.Production

/-! Each projected field descends through the structural type graph.
    Well-foundedness determines the generated range list uniquely. -/
namespace ViveProofs.Surface.Layout.Contracts
open Vive.Surface Vive.Surface.Layout
open Vive.Surface.Package (ranges)
open Vive.Surface.Package.WordRanges (Guards Rows limits interval zero bound pad)
open Vive.Compiler.Package (WordContract)

open Representation (Nested record_inside variant_inside)

theorem record_form (read : form e t = .record fs) : (Ownership.coreType? e t).isSome = false ∧
    e.isRecord t = true ∧ fs = recordFields e t := by
  unfold form at read
  repeat' first | split at read | contradiction
  simp_all

theorem tagged_form (read : form e t = .tagged as) : (Ownership.coreType? e t).isSome = false ∧
    e.isRecord t = false ∧ e.isOutcome t = true ∧ as = arms e t := by
  unfold form at read
  repeat' first | split at read | contradiction
  simp_all

theorem field_at (read : form e t = .record fs) (hit : f ∈ fs) : Nested e f.type t := by
  obtain ⟨_,kind,rfl⟩ := record_form read
  exact record_inside kind hit

theorem field_in (read : form e t = .tagged as) (arm : a ∈ as) (hit : f ∈ a.fields) : Nested e f.type t := by
  obtain ⟨_,no,_,rfl⟩ := tagged_form read
  exact variant_inside no arm hit

private theorem flat {f g : α → List β} (xs : List α) (equal : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp equal
    rw [List.flatMap_cons,List.flatMap_cons,head,ih tail]

private theorem fields_equal {l r : Generator} (same : ∀ x ∈ (xs : Array Field), l x.type = r x.type) :
    parts l off gs xs = parts r off gs xs := by
  unfold parts
  exact flat _ fun f hit => by rw [same _ (Array.mem_toList.mp hit)]

private theorem describe_equal {a b : Generator} (same : ∀ x, Nested e x t → a x = b x) :
    describe e edge a t = describe e edge b t := by
  funext off gs
  unfold describe
  cases read : form e t with
  | external | number => rfl
  | record fs => exact fields_equal (fun _ hit => same _ (field_at read hit))
  | tagged as =>
    change variants a edge off gs as = variants b edge off gs as
    unfold variants
    congr 1
    apply flat
    intro arm hit
    unfold payload
    rw [fields_equal (fun f mem => same _ (field_in read (Array.mem_toList.mp hit) mem))]

theorem Equation.unique (wf : WellFounded (Nested e)) (x : Equation e edge f) (y : Equation e edge g) : f = g := by
  funext t
  induction t using wf.induction with
  | h t ih =>
    funext off gs
    rw [x,y,describe_equal ih]

theorem unique (h : Representation.Certified e) (valid : Equation e edge f) : emitted e edge = f :=
  Equation.unique h.nesting (generated h edge) valid

end ViveProofs.Surface.Layout.Contracts
