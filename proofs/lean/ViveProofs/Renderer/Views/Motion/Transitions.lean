-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Motion.Assignment
import ViveProofs.Renderer.Views.Loans.Resumption

/-! Recover the physical writes from each evaluated statement and
    call route. The checked motion equations remain valid in the
    resumed caller regardless of the callee's returned objects. -/
namespace ViveProofs.Renderer.Views.Motion
open Vive C.Views C.Views.Motion
open C.Scalar (Expr Place)
open C.Scalar.Motion (Need Memo)
variable {vars : Vars} {s t : Slots} {n d : Need}

open C.Views.Loans (touched)
variable {b : Block}

theorem stable (upd : C.Views.Update vars s b t) : Stable vars b s t := by
  cases upd with
  | compound bound =>
    intro i no
    exact (bound i).resolve_right fun h => no (List.contains_iff_mem.mpr h.1)
  | same => exact stay _ _ _
  | word loc ran =>
    apply stablePut _ ran
    intro i h
    unfold touched
    split <;> first | contradiction | simp [loc,h]
  | view dst => exact changed (by simp [touched,dst])
  | ref cap =>
    obtain ⟨_,_,_,which,_,_,_,rfl⟩ := captured cap
    exact changed (by simp [touched,which])

theorem primitive (ok : Facts vars n s) (ran : b.eval vars s heap = some (.running out)) :
    phase b = none ∧ Record vars n b s out.slots := by
  have unchanged := stable (Block.successor ran).2
  cases b
  case calculation => cases ran
  case assign dst e l =>
    obtain ⟨x,ev,rest⟩ := Option.bind_eq_some.mp ran
    obtain ⟨t,put,eq⟩ := Option.bind_eq_some.mp rest
    cases eq
    exact ⟨rfl,assignment ok ev put⟩
  all_goals exact ⟨rfl,plain rfl unchanged⟩

theorem Recorded.primitive {w : Worker} (ok : Recorded p w l s) (valid : Valid p w)
    (fetch : w.fetch l = some b) (ran : b.eval w.vars s heap = some (.running out)) :
    Recorded p w out.label out.slots :=
  let h := Motion.primitive ok ran
  ok.step valid fetch (Block.successor ran).1 h.1 h.2

theorem Recorded.restore {w : Worker} (ok : Recorded p w l s) (valid : Valid p w)
    (fetch : w.fetch l = some (.call call_)) (edge : k ∈ (Block.call call_).targets)
    (placed : call_.routes w.vars params = some rs) : Recorded p w k (Call.restore s t rs) :=
  ok.keep valid fetch edge rfl (fun _ h => Loans.unmodified placed h)

end ViveProofs.Renderer.Views.Motion
