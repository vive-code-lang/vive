-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Folding.Stored

/-! A literal without a solved site contributes no value. Otherwise
    its carrier must represent it, and a stored occurrence also
    contributes the exact nominal interval check. -/

namespace ViveProofs.Inference.Package.Intervals.Folding

open Vive.Surface Vive.Surface.Elaboration

open NumericRequirements (carrier_iff)
open Constants (Fold)

private theorem beyond (s : Bool) (n : Int) :
    (decide (n < (if s then -(2^63) else 0)) || decide (n > (if s then 2^63-1 else 2^64-1))) = true ↔ ¬fits s n := by
  cases s <;> simp [fits] <;> omega

private theorem carries (g : View) (ty : Ty) (n : Int) (numeric : ty ≠ .named "Bool")
    (bound : fits (negative g ty n) n) :
    Computes g (if g.binder == some ty then modify fun st => {st with needs := st.needs.carrier n} else pure ())
      (Condition.test (Permit g ty n)) := by
  intro c _
  have b : -(2^63) ≤ n ∧ n ≤ 2^64-1 := by unfold fits at bound; split at bound <;> omega
  by_cases rigid : g.binder = some ty
  · simp only [beq_iff_eq,rigid,↓reduceIte]
    exact ⟨rfl,rfl,(·.carrier n),fun d _ => by
      change (c.needs.carrier n).accepts d ↔ _
      rw [carrier_iff _ n b.1 b.2]
      simp [Condition.test,Permit,rigid,numeric,bound]⟩
  · simp only [beq_iff_eq,rigid,↓reduceIte]
    exact ⟨rfl,rfl,id,fun d _ => by simp [Condition.test,Permit,rigid,numeric,bound]⟩

theorem load (g : View) (e : Expr) (n : Int) :
    Computes g (Constants.literal e n) (literal g e n) := by
  rintro c rfl
  simp only [Constants.literal,read_get,literal,typeAt]
  cases hit : c.exprs[e.site.key]? with
  | none => exact Computes.pure none c rfl
  | some info =>
    change Decides c (Condition.test (Permit (view c) info.type n) >>= fun _ => store (view c) e (some n)) _
    by_cases bool : info.type = .named "Bool"
    · simp only [beq_iff_eq,bool,↓reduceIte]
      intro d _ h
      exact h.2.1.1 rfl
    have guard_ := beyond (negative (view c) info.type n) n
    unfold negative at guard_
    dsimp only [view] at guard_
    simp only [beq_iff_eq,bool,↓reduceIte,pure_bind]
    by_cases fit : fits (negative (view c) info.type n) n
    · have interval := carries (view c) info.type n bool fit
      have step := interval.then_ fun _ => finish (view c) e (some n) false
      have post := step c rfl
      simp only [view,beq_iff_eq] at post
      have safe := mt guard_.mp (not_not_intro fit)
      by_cases rigid : c.binder? = some info.type
      · rw [if_pos rigid] at post ⊢
        rw [if_neg safe]
        exact post
      · rw [if_neg rigid] at post ⊢
        rw [if_neg safe]
        exact post
    · have bad := guard_.mpr fit
      by_cases rigid : c.binder? = some info.type
      · rw [if_pos rigid,if_pos bad]
        exact fun d _ h => fit h.2.1.2.1
      · rw [if_neg rigid,if_pos bad]
        exact fun d _ h => fit h.2.1.2.1

end ViveProofs.Inference.Package.Intervals.Folding
