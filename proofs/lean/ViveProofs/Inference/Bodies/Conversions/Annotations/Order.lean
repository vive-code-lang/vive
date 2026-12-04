-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Annotations.Principal
import ViveProofs.Inference.Bodies.Occurrences.Rows.Views

/-! Permuting the monomorphic declarations preserves
    full elaboration and the returned expression,
    conversion, binding and signature annotations. -/
namespace ViveProofs.Inference.Bodies.Conversions.Annotations
open Vive.Surface Vive.Surface.Elaboration Unification

open Occurrences.Rows (Rules SameReports)
open Headers (Schema)
open Finalization (plan Monomorphic)
open Checking (Scalars)
open Replacements (AnnotatedViews)

variable {ws vs : Array Work} {s : Schema}

theorem selection (m : Permutation.Members ws.toList vs.toList) : selected s ws = selected s vs :=
  Permutation.chosen_same m

theorem catalogued (m : Permutation.Members ws.toList vs.toList) : rules s ws = rules s vs := by
  have fam : typing s ws = typing s vs := Permutation.interpretations m
  have rows : At s ws = At s vs := by unfold At;rw [selection m]
  unfold rules
  rw [fam,rows]

theorem accepted_same (perm : ws.toList.Perm vs.toList) (ok : Accepts s ws ext) : Accepts s vs ext := by
  refine ⟨Permutation.accepted perm ok.1,?_⟩
  intro a hit
  have p := ok.2 a ((Permutation.mem perm a).mpr hit)
  rw [catalogued (Permutation.members perm)] at p
  exact p

theorem agrees (perm : ws.toList.Perm vs.toList) (left : ResultFor s ws ext a) (right : ResultFor s vs ext' b) : SameReports a b := by
  have reg := catalogued (s := s) (Permutation.members perm)
  exact ⟨Permutation.tables (Permutation.members perm) left.types right.types,
    Rules.permutes perm (congrArg Rules.Chosen reg.symm) left.reports right.reports⟩

theorem permutes (first : Profile src env) (other : Monomorphic units)
    (scalar : Scalars env) (views : AnnotatedViews (workList src)) (perm : (workList src).toList.Perm (workList units).toList)
    (ok : checkPrepared src env ext pub = .ok out) :
    ∃ m, checkPrepared units env ext pub = .ok m ∧ SameReports out m := by
  have eq := Permutation.mem perm
  have schema : plan src env = plan units env := Headers.specification_same first.2.distinct.unique eq
  have form_ : Profile units env := ⟨other,schema ▸ (Permutation.plain perm first.2.from_units).1⟩
  have view_ : AnnotatedViews (workList units) := fun w hit => views w ((eq w).mpr hit)
  have left := verified first ok
  rw [schema] at left
  obtain ⟨m,ready⟩ := (prepare_iff (pub := pub) form_ scalar view_).mpr (accepted_same perm left.accepted)
  exact ⟨m,ready,agrees perm left (verified form_ ready)⟩

end ViveProofs.Inference.Bodies.Conversions.Annotations
