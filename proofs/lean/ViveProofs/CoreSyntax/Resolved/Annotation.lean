-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Frontend.Header
import ViveProofs.CoreSyntax.Header.Fields

/-! A type annotation specifies either one name, alternatives in the
    authored order, or an ordered pair of origins (VC-005). -/

namespace ViveProofs.CoreSyntax.Resolved
open Vive.Core
open Vive.SourceSlots (identifier)
open Vive.Frontend.Header (annotation)
open CoreSyntax.Header (Name bind_iff identifier_iff)

private theorem names_iff : (names : List String).mapM identifier = .ok xs ↔
    names = xs ∧ ∀ n ∈ names, Name n := by
  induction names generalizing xs with
  | nil => simp [pure, Except.pure]
  | cons head tail ih =>
    rw [List.mapM_cons]
    simp only [bind_iff, identifier_iff, ih, pure, Except.pure, Except.ok.injEq, List.forall_mem_cons]
    constructor
    · rintro ⟨_,⟨h,rfl⟩,_,⟨rfl,t⟩,rfl⟩
      exact ⟨rfl,h,t⟩
    · rintro ⟨rfl,h,t⟩
      exact ⟨head, ⟨h,rfl⟩, tail, ⟨rfl,t⟩, rfl⟩

inductive Annotation (raw : String) : String → Option (LoanOrigin String) → Prop where
  | plain (source : raw.splitOn "@" = [ty]) : Annotation raw ty none
  | choices (source : raw.splitOn "@" = [ty,roots]) (single : roots.splitOn "&" = [names])
      (ordered : names.splitOn "|" = first :: rest) (valid : ∀ n ∈ first :: rest, Name n) :
      Annotation raw ty (some (LoanOrigin.choices first rest ()))
  | pair (source : raw.splitOn "@" = [ty,roots]) (paired : roots.splitOn "&" = [a,b])
      (first : Name a) (second : Name b) : Annotation raw ty (some (.product a b))

theorem annotation_iff : annotation name raw = .ok (ty,origins) ↔ Annotation raw ty origins := by
  constructor
  · intro parsed
    unfold annotation at parsed
    split at parsed
    · rename_i rawTy spelling
      cases parsed
      exact .plain spelling
    · rename_i rawTy roots spelling
      split at parsed
      · rename_i names one
        obtain ⟨xs,read,done⟩ := Result.bind_ok parsed
        cases xs with
        | nil => contradiction
        | cons head tail =>
          cases done
          obtain ⟨full,valid⟩ := names_iff.mp read
          exact .choices spelling one full (full ▸ valid)
      · rename_i a b pair
        simp only [bind_iff, identifier_iff, pure, Except.pure, Except.ok.injEq] at parsed
        obtain ⟨_,⟨va,rfl⟩,_,⟨vb,rfl⟩,eq⟩ := parsed
        cases eq
        exact .pair spelling pair va vb
      · contradiction
    · contradiction
  · intro parsed
    cases parsed with
    | plain spelling => rw [annotation, spelling]; rfl
    | choices spelling single ordered valid =>
      have read := names_iff.mpr ⟨rfl,valid⟩
      simp [annotation, spelling, single, ordered, read, bind, Except.bind, pure, Except.pure]
    | pair spelling paired a b =>
      simp [annotation, spelling, paired, identifier_iff.mpr ⟨a,rfl⟩, identifier_iff.mpr ⟨b,rfl⟩,
        bind, Except.bind, pure, Except.pure]

theorem Annotation.names (h : Annotation raw ty (some origins)) :
    ∀ n ∈ origins.roots, Name n := by
  generalize e : some origins = value at h
  cases h with
  | plain _ => contradiction
  | @choices _ _ head tail _ _ _ valid =>
    cases e
    cases tail <;> exact valid
  | pair _ _ a b =>
    cases e
    simp [LoanOrigin.roots, a, b]

end ViveProofs.CoreSyntax.Resolved
