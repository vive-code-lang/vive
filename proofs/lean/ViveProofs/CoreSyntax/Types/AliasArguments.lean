-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.TypeTraversal

/-! Expanded alias arguments, including those that only distinguish nominal types. -/
namespace ViveProofs.CoreSyntax.Types.AliasArguments
open Vive.Core Ty

private theorem sharedSlice_inj (x y : Ty) : sharedSlice x = sharedSlice y ↔ x = y := by
  unfold sharedSlice
  split <;> split <;> simp_all [eq_comm]

private abbrev Arg (bs : List (String × Ty)) (p : String) := (Ty.var p).subst bs true

/-- Two alias instances coincide exactly when the substitutions agree on
    every type parameter present in the expanded body. -/
theorem expand_eq_iff (t : Ty) (bs cs : List (String × Ty)) :
    t.subst bs true = t.subst cs true ↔
      ∀ p, t.anyTerm (· == .var p) → (Ty.var p).subst bs true = (Ty.var p).subst cs true := by
  induction t using Ty.rec (motive_2 := fun ts =>
    ts.map (·.subst bs true) = ts.map (·.subst cs true) ↔
      ∀ p, anyTerms (· == .var p) ts → Arg bs p = Arg cs p)
  case nil => simp [anyTerms]
  case cons t ts ti tsi =>
    simp only [List.map_cons, List.cons.injEq, ti, tsi, anyTerms, Bool.or_eq_true]
    exact ⟨fun h p w => w.elim (h.1 p) (h.2 p),
      fun h => ⟨fun p w => h p (.inl w), fun p w => h p (.inr w)⟩⟩
  all_goals conv => rhs; enter [p]; lhs; rw [Ty.anyTerm.eq_def]
  all_goals simp [Ty.inner?, Ty.subst, Ty.withInner, sharedSlice_inj, Arg] at *
  all_goals assumption

/-- Every declared parameter still occurs after expanding the right-hand side. -/
def Retains (ps : List String) (t : Ty) := ∀ p ∈ ps, t.anyTerm (· == .var p) = true

private theorem zip_inj (ps : List String) (xs ys : List Ty) (distinct : ps.Nodup)
    (left : xs.length = ps.length) (right : ys.length = ps.length)
    (agree : ∀ p ∈ ps, Arg (ps.zip xs) p = Arg (ps.zip ys) p) : xs = ys := by
  induction ps generalizing xs ys with
  | nil => simp_all
  | cons p ps ih =>
    cases xs with
    | nil => simp at left
    | cons x xs =>
      cases ys with
      | nil => simp at right
      | cons y ys =>
        have first := agree p (.head _)
        simp [Arg, Ty.subst] at first
        obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
        rw [List.cons.injEq]
        refine ⟨first, ih xs ys tail (by simpa using left) (by simpa using right) ?_⟩
        intro q mem
        have ne : (q == p) = false := beq_eq_false_iff_ne.mpr fun eq => fresh (eq ▸ mem)
        simpa [Arg, Ty.subst, List.lookup, ne] using agree q (.tail _ mem)

/-- For a well-formed application, equality of expanded types forces
    equality of the full lists of type arguments, in declaration order. -/
theorem Retains.injective (retained : Retains ps t) (distinct : ps.Nodup)
    (left : xs.length = ps.length) (right : ys.length = ps.length)
    (eq : t.subst (ps.zip xs) true = t.subst (ps.zip ys) true) : xs = ys :=
  zip_inj ps xs ys distinct left right fun p mem =>
    (expand_eq_iff t _ _).mp eq p (retained p mem)

end ViveProofs.CoreSyntax.Types.AliasArguments
