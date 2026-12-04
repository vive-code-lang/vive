-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.StorageCall.Variant.Branch

/-! The complete list of named branches derives the maintained
    EBNF exactly when the physical reader returns those branches. -/
namespace ViveProofs.CoreSyntax.Ebnf.StorageCall
open Vive.Core (Proc Record Line Result)
open Vive.Core.Syntax.Variants (alternatives matchValue)
open Vive.Source (splitClause)
open Header (Split splitClause_iff)
open Physical.Nominal (Sections sections_iff)
open Types (Each each_iff)
namespace Variant
open Grammar.Rule (literal token ref many)

private def next (a : Arm) := "|" :: spell a

private theorem after_ (schema : Schema g) : Accepts g (.seq (literal "|") term) ws ↔ ∃ a, Named a ∧ ws = next a := by
  simp only [keyword,branch schema]
  constructor
  · rintro ⟨_,rfl,a,ok,rfl⟩; exact ⟨a,ok,rfl⟩
  · rintro ⟨a,ok,rfl⟩; exact ⟨_,rfl,a,ok,rfl⟩

private theorem printed (a : Arm) (xs : List Arm) :
    Sections.print ((a::xs).map spell) = spell a ++ xs.flatMap next := by
  induction xs generalizing a with
  | nil => simp [Sections.print]
  | cons b xs ih =>
    change spell a ++ "|" :: Sections.print ((b::xs).map spell) = _
    rw [ih,List.flatMap_cons]
    rfl

theorem arms_iff (schema : Schema g) : Accepts g (ref "storage-branches") ws ↔ ∃ arms, Arms ws arms ∧ Declared arms := by
  rw [reference schema.branches,group,sequence]
  simp only [branch schema,series (fun _ => after_ schema)]
  constructor
  · rintro ⟨_,_,rfl,⟨a,h,rfl⟩,xs,all,rfl⟩
    have named : Declared (a::xs) := List.forall_mem_cons.mpr ⟨h,all⟩
    rw [←printed]
    exact ⟨a::xs,named.arms (by simp),named⟩
  · rintro ⟨arms,h,named⟩
    cases arms with
    | nil => exact (h.nonempty rfl).elim
    | cons x xs =>
      rw [h.original,printed]
      obtain ⟨first,rest⟩ := List.forall_mem_cons.mp named
      exact ⟨_,_,rfl,⟨x,first,rfl⟩,xs,rest,rfl⟩

theorem grammar_iff (schema : Schema g) : Accepts g (ref "storage-branches") ws ↔ ∃ arms, read ws = .ok arms ∧ Declared arms := by
  simp only [arms_iff schema,read_iff]

end Variant

end ViveProofs.CoreSyntax.Ebnf.StorageCall
