-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Profiles.Unit

/-! Linked definitions use the same resolution order and symbols
    in each selected unit. Unresolved names agree as well. -/
namespace ViveProofs.Renderer.Profiles
open Vive.C.Scalar Vive.C.Scalar.Profiles
variable {strategy : Strategy}

theorem resolver (link : Units strategy hs cs) (sym : String) :
    Workers strategy (Worker.resolve hs sym) (Worker.resolve cs sym) := by
  change Workers strategy (Worker.resolveWith Parser.parseWorker hs sym) (Worker.resolveWith Parser.parseWorker cs sym)
  induction link with
  | empty => exact .absent
  | @more hot cold _ _ pair _ _ ih =>
    rw [Worker.resolveWith_cons,Worker.resolveWith_cons]
    generalize Parser.parseWorker hot = a at *
    generalize Parser.parseWorker cold = b at *
    cases pair with
    | absent => exact ih
    | @present h c p =>
      by_cases named : c.name = sym
      · simpa [Option.filter,strategy.named p,named] using Workers.present p
      · simpa [Option.filter,strategy.named p,named,beq_eq_false_iff_ne] using ih

theorem foreign (link : Units strategy hs cs) (sym : String) :
    Foreign.resolve hs sym = Foreign.resolve cs sym := by
  unfold Foreign.resolve
  induction link with
  | empty => rfl
  | more _ eq _ ih => simp only [List.findSome?_cons,handlers eq,ih]

end ViveProofs.Renderer.Profiles

namespace ViveProofs.Renderer.Profiles
open Vive.C.Scalar Vive.C.Scalar.Profiles
variable {strategy : Strategy}

theorem resolve (link : Units strategy hs cs) (cold : Worker.resolve cs sym = some c) :
    ∃ h, Worker.resolve hs sym = some h ∧ Nonempty (strategy.Pair h c) := by
  have pair := resolver link sym
  rw [cold] at pair
  cases hit : Worker.resolve hs sym <;> rw [hit] at pair <;> cases pair
  rename_i p
  exact ⟨_,rfl,⟨p⟩⟩

theorem paired (link : Units strategy hs cs) (hot : Worker.resolve hs sym = some h) (cold : Worker.resolve cs sym = some c) :
    Nonempty (strategy.Pair h c) := by
  obtain ⟨_,hit,ok⟩ := resolve link cold
  cases Option.some.inj (hit.symm.trans hot)
  exact ok

end ViveProofs.Renderer.Profiles
