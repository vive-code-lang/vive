-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Unit

/-! Linked definitions use the same resolution order and symbols
    in each selected unit. Unresolved names agree as well. -/
namespace ViveProofs.Renderer.Profiles
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {offer : Providers}

theorem resolver (link : Definitions offer hs cs) (sym : String) :
    Workers offer (Worker.resolve hs sym) (Worker.resolve cs sym) := by
  change Workers offer (Worker.resolveWith Parser.parseWorker hs sym) (Worker.resolveWith Parser.parseWorker cs sym)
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
      · simpa [Option.filter,p.named,named] using Workers.present p
      · simpa [Option.filter,p.named,named,beq_eq_false_iff_ne] using ih

theorem foreign (link : Definitions offer hs cs) (sym : String) :
    Foreign.resolve hs sym = Foreign.resolve cs sym := by
  unfold Foreign.resolve Foreign.resolveIn
  induction link with
  | empty => rfl
  | more _ eq _ ih => simp only [List.findSome?_cons,handlers eq,ih]


theorem resolve (link : Definitions offer hs cs) (cold : Worker.resolve cs sym = some c) :
    ∃ h, Worker.resolve hs sym = some h ∧ Nonempty (Pair h c offer) := by
  have pair := resolver link sym
  rw [cold] at pair
  cases hit : Worker.resolve hs sym <;> rw [hit] at pair <;> cases pair
  rename_i p
  exact ⟨_,rfl,⟨p⟩⟩

theorem paired (link : Definitions offer hs cs) (hot : Worker.resolve hs sym = some h) (cold : Worker.resolve cs sym = some c) :
    Nonempty (Pair h c offer) := by
  obtain ⟨_,hit,ok⟩ := resolve link cold
  cases Option.some.inj (hit.symm.trans hot)
  exact ok

end ViveProofs.Renderer.Profiles
