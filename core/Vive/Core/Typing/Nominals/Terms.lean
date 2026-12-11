-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.TypeTraversal

/-! Structural type syntax and the compiler traversals that inspect it. -/
namespace Vive.Core.Typing.Nominals

def parts : Ty → List Ty
  | .named _ ts => ts
  | .view _ t | .array _ t | .arrayPrefix _ t | .destinations t | .destination t | .cell t | .buf t
  | .slots t | .compact t | .ref t | .slice t => [t]
  | _ => []

theorem smaller (h : u ∈ parts t) : sizeOf u < sizeOf t := by
  cases t <;> simp [parts] at h
  case named n ts => have := List.sizeOf_lt_of_mem h; simp; omega
  all_goals subst u; simp <;> omega

def terms (t : Ty) : List Ty := t :: (parts t).attach.flatMap (fun c => terms c.val)
termination_by sizeOf t
decreasing_by exact smaller c.property

theorem mem_terms : u ∈ terms t ↔ u = t ∨ ∃ c ∈ parts t, u ∈ terms c := by
  rw [terms,List.mem_cons,List.mem_flatMap]; simp

theorem self (t) : t ∈ terms t := mem_terms.mpr (.inl rfl)
theorem nested (h : u ∈ terms t) : terms u ⊆ terms t := by
  rcases mem_terms.mp h with rfl | ⟨c,hc,k⟩
  · simp
  exact fun _ hu => mem_terms.mpr (.inr ⟨c,hc,nested k hu⟩)
termination_by sizeOf t
decreasing_by exact smaller hc

theorem subst_parts (h : ∀ n, t ≠ .var n) :
    parts (t.subst bindVars) = (parts t).map (·.subst bindVars) := by
  cases t <;> simp_all [parts,Ty.subst]

theorem anyTerm_eq (test : Ty → Bool) (t : Ty) :
    t.anyTerm test = (terms t).any test := by
  induction t using Ty.rec (motive_2 := fun ts => ts.any (Ty.anyTerm test) = (ts.flatMap terms).any test)
  case nil => simp
  case cons u us one rest => simp only [List.any_cons, List.flatMap_cons, List.any_append, rest, one]
  all_goals rw [Ty.anyTerm.eq_def, terms]; simp_all [parts, Ty.inner?, Ty.anyTerms_eq]

def onNamed (visit : σ → String → List Ty → σ) (acc : σ) : Ty → σ
  | .named n args => visit acc n args
  | _ => acc

theorem foldNamed_eq (visit : σ → String → List Ty → σ) (acc : σ) (t : Ty) :
    t.foldNamed visit acc = (terms t).foldl (onNamed visit) acc := by
  induction t using Ty.rec (motive_2 := fun ts => ∀ acc,
    ts.foldl (Ty.foldNamed visit) acc = (ts.flatMap terms).foldl (onNamed visit) acc) generalizing acc
  case nil => simp
  case cons u us one rest acc => simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append, rest, one]
  all_goals rw [Ty.foldNamed.eq_def, terms]; simp_all [parts, Ty.inner?, onNamed]

end Vive.Core.Typing.Nominals
