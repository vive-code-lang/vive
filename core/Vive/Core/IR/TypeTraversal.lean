-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

/-! Walk type syntax, including nominal arguments absent from stored fields. -/
namespace Vive.Core.Ty

/-- The type inside a unary constructor. Nominal arguments are handled separately. -/
@[inline] def inner? : Ty → Option Ty
  | .view _ t | .array _ t | .arrayPrefix _ t | .destinations t | .destination t | .cell t
  | .buf t | .slots t | .compact t | .ref t | .slice t => some t
  | _ => none

/-- Rebuild a unary type after matching its child. -/
@[inline] def withInner (ty value : Ty) : Ty :=
  match ty with
  | .array n _ => .array n value
  | .arrayPrefix n _ => .arrayPrefix n value
  | .view w _ => .view w value
  | .slice _ => .slice value
  | .ref _ => .ref value
  | .buf _ => .buf value
  | .cell _ => .cell value
  | .slots _ => .slots value
  | .compact _ => .compact value
  | .destination _ => .destination value
  | .destinations _ => .destinations value
  | _ => ty

theorem inner_lt (h : inner? t = some u) : sizeOf u < sizeOf t := by
  cases t <;> simp [inner?] at h
  all_goals subst u; simp <;> omega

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
