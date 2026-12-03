-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Storage
import Vive.Core.Typing.Nominals

/-! Relate the two structural scans to the compiler's type syntax.
    Their decisions include type arguments and enclosing containers. -/
namespace Vive.Core.CallPolicy.Storage
open Typing.Nominals (parts terms mem_terms smaller)

def Host (t : Ty) := ∃ kind, Ty.host kind ∈ terms t
def Names (t : Ty) (n : String) := ∃ args, Ty.named n args ∈ terms t

private def wanted (provider : String → Bool) : Ty → Prop
  | .host _ => True
  | .named n _ => provider n
  | _ => False

private theorem uses_parts (provider : String → Bool) (t : Ty) :
    uses provider t ↔ wanted provider t ∨ ∃ u ∈ parts t, uses provider u := by
  cases t <;> simp [uses,wanted,parts]

private theorem uses_terms (provider : String → Bool) (t : Ty) :
    uses provider t ↔ ∃ u ∈ terms t, wanted provider u := by
  rw [uses_parts]
  constructor
  · rintro (head | ⟨c,m,hit⟩)
    · exact ⟨t,mem_terms.mpr (.inl rfl),head⟩
    obtain ⟨u,used,test⟩ := (uses_terms provider c).mp hit
    exact ⟨u,mem_terms.mpr (.inr ⟨c,m,used⟩),test⟩
  · rintro ⟨u,mem,test⟩
    rcases mem_terms.mp mem with same | ⟨c,m,used⟩
    · exact .inl (same ▸ test)
    exact .inr ⟨c,m,(uses_terms provider c).mpr ⟨u,used,test⟩⟩
termination_by sizeOf t
decreasing_by all_goals exact smaller m

theorem uses_iff (provider : String → Bool) (t : Ty) :
    uses provider t ↔ Host t ∨ ∃ n, Names t n ∧ provider n := by
  rw [uses_terms]
  constructor
  · rintro ⟨u,mem,test⟩
    unfold wanted at test
    split at test
    · exact .inl ⟨_,mem⟩
    · exact .inr ⟨_,⟨_,mem⟩,test⟩
    · exact test.elim
  · rintro (⟨_,mem⟩ | ⟨_,⟨_,mem⟩,test⟩)
    · exact ⟨_,mem,True.intro⟩
    · exact ⟨_,mem,test⟩

private theorem names_parts (t : Ty) (n : String) :
    Names t n ↔ (∃ args, Ty.named n args = t) ∨ ∃ c ∈ parts t, Names c n := by
  constructor
  · rintro ⟨args,hit⟩
    rcases mem_terms.mp hit with same | ⟨c,child,used⟩
    · exact .inl ⟨args,same⟩
    exact .inr ⟨c,child,args,used⟩
  · rintro (⟨args,same⟩ | ⟨c,child,args,used⟩)
    · exact ⟨args,mem_terms.mpr (.inl same)⟩
    exact ⟨args,mem_terms.mpr (.inr ⟨c,child,used⟩)⟩

theorem collect_iff (caller : String) (t : Ty) (acc : List (String × String)) :
    (a,b) ∈ collect caller acc t ↔ (a,b) ∈ acc ∨ a = caller ∧ Names t b := by
  revert acc
  induction t using Ty.rec (motive_2 := fun ts => ∀ acc,
    (a,b) ∈ ts.foldl (fun es u => collect caller es u) acc ↔
      (a,b) ∈ acc ∨ a = caller ∧ ∃ c ∈ ts, Names c b)
  case nil => simp
  case cons u us one rest acc => simp [one,rest,and_or_left,or_assoc]
  case named n ts children =>
    intro acc
    rw [names_parts,collect,children]
    simp [parts,and_or_left,or_assoc,or_left_comm]
  all_goals intro acc; rw [names_parts]; simp_all [collect,parts]

end Vive.Core.CallPolicy.Storage
