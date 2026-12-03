-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Intervals.Folding.Atoms

/-! Writing a folded constant into the site map preserves all type
    annotations. If the value is stored or explicitly checked,
    its interval condition is exact membership. -/

namespace ViveProofs.Inference.Package.Intervals.Folding

open Vive.Surface Vive.Surface.Elaboration

open NumericRequirements (Legal containing_iff)

private def Needed (c : Constants) (e : Expr) (check : Bool) := check = true ∨ e.site.key ∈ c.stored

private theorem with_value {c : Constants} {e : Expr} (hit : c.exprs[e.site.key]? = some info)
    (n : Int) (check : Bool) (d : NumericDomain) :
    (store (view c) e (some n) check).accepts d ↔ (Needed c e check →
      ∀ range, (if c.binder? = some info.type then some d else c.types.domain info.type) = some range →
        range.lower ≤ n ∧ n ≤ range.upper) := by
  simp only [store,InRange,typeAt,hit,Option.map_some,Option.some.injEq]
  simp [view,View.domain,Needed]

private theorem same_needs {check : Bool} {c : Constants} {e : Expr} (hit : c.exprs[e.site.key]? = some info)
    (h : ∀ d, (store (view c) e (some n) check).accepts d) :
    Decides c (store (view c) e (some n) check)
      (.ok (some n) {c with exprs := c.exprs.insert e.site.key {info with constant := some n}}) :=
  ⟨updated hit _ _,rfl,id,fun d _ => (and_iff_left (h d)).symm⟩

theorem finish (g : View) (e : Expr) (v : Option Int) (check : Bool) :
    Computes g (Constants.finish e v check) (store g e v check) := by
  rintro c rfl
  simp only [Constants.finish,read_get]
  cases hit : c.exprs[e.site.key]? with
  | none =>
    exact ⟨rfl,rfl,id,by simp [store,InRange,hit]⟩
  | some info =>
    cases v with
    | none => exact ⟨rfl,rfl,id,by simp [store,InRange]⟩
    | some n =>
      simp only [Bool.or_eq_true,← Std.HashSet.mem_iff_contains,beq_iff_eq]
      by_cases guard_ : check = true ∨ e.site.key ∈ c.stored
      · simp only [guard_,↓reduceIte]
        have need : Needed c e check := guard_
        by_cases rigid : c.binder? = some info.type
        · simp only [rigid,↓reduceIte]
          refine ⟨updated hit _ _,rfl,(·.containing n),fun d legal => ?_⟩
          rw [with_value hit]
          simp [need,rigid,containing_iff _ _ legal]
        · simp only [rigid,↓reduceIte]
          cases ty : c.types.domain info.type with
          | none => exact same_needs hit (fun _ => by simp [with_value hit,rigid,ty])
          | some interval =>
            by_cases bad : n < interval.lower ∨ n > interval.upper
            · simp only [decide_eq_true_eq,bad,↓reduceIte]
              intro d legal h
              simp [with_value hit,need,rigid,ty] at h
              omega
            · simp only [decide_eq_true_eq,bad,↓reduceIte]
              exact same_needs hit (fun _ => by simp [with_value hit,need,rigid,ty]; omega)
      · simp only [guard_,↓reduceIte]
        exact same_needs hit (fun _ => by simp [with_value hit, Needed,guard_])

end ViveProofs.Inference.Package.Intervals.Folding
