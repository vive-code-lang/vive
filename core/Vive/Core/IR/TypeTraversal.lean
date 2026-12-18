-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

/-! Walk type syntax, including nominal arguments absent from stored fields. -/
namespace Vive.Core.Ty

mutual
  /-- Stop at the first matching subterm. -/
  @[specialize test] def anyTerm (test : Ty → Bool) (t : Ty) : Bool :=
    test t || match t with
    | .named _ args => anyTerms test args
    | other => match _h : other.inner? with
      | some u => anyTerm test u
      | none => false
  termination_by sizeOf t
  decreasing_by
    · simp_wf; omega
    · exact inner_lt _h

  @[specialize test] def anyTerms (test : Ty → Bool) : List Ty → Bool
    | [] => false
    | t :: ts => anyTerm test t || anyTerms test ts
  termination_by ts => sizeOf ts
end

theorem anyTerms_eq (test : Ty → Bool) (ts : List Ty) :
    anyTerms test ts = ts.any (anyTerm test) := by
  induction ts <;> simp_all [anyTerms]

/-- Visit each type before its contained types, including nominal arguments. -/
@[specialize visit] def foldTerms (visit : σ → Ty → σ) (acc : σ) (t : Ty) : σ :=
  match t with
  | .named _ args => args.foldl (foldTerms visit) (visit acc t)
  | u => match _h : u.inner? with
    | some v => foldTerms visit (visit acc u) v
    | none => visit acc u
termination_by sizeOf t
decreasing_by
  · decreasing_tactic
  · exact inner_lt _h

/-- Visit each nominal before its arguments, in source order. -/
abbrev foldNamed (visit : σ → String → List Ty → σ) :=
  foldTerms (fun s t => if let .named n args := t then visit s n args else s)

/-- Select terms in one traversal, retaining only matches. -/
@[specialize f] def collectTerms (f : Ty → Option α) (t : Ty) : List α :=
  (t.foldTerms (fun xs ty => match f ty with | some v => v :: xs | none => xs) []).reverse

end Vive.Core.Ty
