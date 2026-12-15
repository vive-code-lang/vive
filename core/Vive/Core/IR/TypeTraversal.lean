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

/-- Visit each nominal before its arguments, in source order. -/
@[specialize visit] def foldNamed (visit : σ → String → List Ty → σ) (acc : σ) (t : Ty) : σ :=
  match t with
  | .named n args => args.foldl (foldNamed visit) (visit acc n args)
  | other => match _h : other.inner? with
    | some u => foldNamed visit acc u
    | none => acc
termination_by sizeOf t
decreasing_by
  · decreasing_tactic
  · exact inner_lt _h

end Vive.Core.Ty
