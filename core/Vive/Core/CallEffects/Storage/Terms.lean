-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Storage
import Vive.Core.Typing.Nominals.Terms

/-! Relate the two structural scans to the compiler's type syntax.
    Their decisions include type arguments and enclosing containers. -/
namespace Vive.Core.CallPolicy.Storage
open Typing.Nominals (terms anyTerm_eq foldNamed_eq onNamed)

def Host (t : Ty) := ∃ kind, Ty.host kind ∈ terms t
def Names (t : Ty) (n : String) := ∃ args, Ty.named n args ∈ terms t

theorem uses_iff (provider : String → Bool) (t : Ty) :
    uses provider t ↔ Host t ∨ ∃ n, Names t n ∧ provider n := by
  rw [uses, anyTerm_eq, List.any_eq_true]
  constructor
  · rintro ⟨u,mem,test⟩
    split at test
    · exact .inl ⟨_,mem⟩
    · exact .inr ⟨_,⟨_,mem⟩,test⟩
    · contradiction
  · rintro (⟨_,mem⟩ | ⟨_,⟨_,mem⟩,test⟩)
    · exact ⟨_,mem,rfl⟩
    · exact ⟨_,mem,test⟩

theorem mem_foldl {step : List β → α → List β} {P : α → Prop} (xs : List α) (acc : List β)
    (site : ∀ acc a, x ∈ step acc a ↔ x ∈ acc ∨ P a) :
    x ∈ xs.foldl step acc ↔ x ∈ acc ∨ ∃ a ∈ xs, P a := by
  induction xs generalizing acc <;> simp_all [or_assoc]

theorem collect_iff (caller : String) (t : Ty) (acc : List (String × String)) :
    (a,b) ∈ collect caller acc t ↔ (a,b) ∈ acc ∨ a = caller ∧ Names t b := by
  let visit := fun es (n : String) (_ : List Ty) => (caller,n) :: es
  have site (es) (u : Ty) :
      (a,b) ∈ onNamed visit es u ↔ (a,b) ∈ es ∨ a = caller ∧ ∃ args, u = .named b args := by
    cases u <;> simp [onNamed, visit, or_comm, eq_comm]
  rw [collect, foldNamed_eq, mem_foldl _ _ site]
  constructor
  · rintro (hit | ⟨_,m,rfl,args,rfl⟩)
    · exact .inl hit
    · exact .inr ⟨rfl,args,m⟩
  · rintro (hit | ⟨rfl,args,m⟩)
    · exact .inl hit
    · exact .inr ⟨_,m,rfl,args,rfl⟩

end Vive.Core.CallPolicy.Storage
