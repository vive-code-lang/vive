-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Rebase
import ViveProofs.Renderer.Motion.Linear
import ViveProofs.Renderer.Motion.Mutation

/-! Incrementing the public base moves its current affine equation.
    The private cell retains its old value, represented by the new
    base with an adjusted offset until the latch executes. -/
namespace ViveProofs.Renderer.Motion
open Vive.C.Scalar Vive.C.Scalar.Motion
variable {a : Address} {s : Store} {b : Fragment} {m : Memo} {n : Need}

theorem increased (value : s (a p) = some (cell v)) (delta : UInt64) (k : Continuation) :
    (bump p delta).exec a k (State.enter [] s) = k (State.enter [] (put s (a p) (cell (v+delta)))) := by
  rw [bump,Action.exec,sum value]
  change ((State.enter [] s).write a (.outer p) (v+delta).toNat).bind k = _
  rw [wrote value]
  rfl

private theorem increment (value : s (a p) = some (cell v)) (delta : UInt64) :
    (Fragment.mk [] [bump p delta] next).exec a s = some ⟨next,put s (a p) (cell (v+delta))⟩ :=
  increased value delta _

theorem rebased (keep : Renews a (.transfer b) n m) (prev : Facts n a s) (ran : b.exec a s = some out) :
    Stored a out.store m := by
  obtain ⟨old,hit,shift⟩ := renews keep
  cases shift with
  | inc f delta next distinct =>
    obtain ⟨v,base,key⟩ := (equation f).mp (prev.saved _ hit)
    rw [increment base] at ran
    cases Option.some.inj ran
    apply (equation _).mpr
    refine ⟨v+delta,?_,?_⟩
    · simp [Linear.rebase,put]
    · rw [rebase_eval]
      simpa only [Linear.rebase,put,if_neg distinct] using key

end ViveProofs.Renderer.Motion
