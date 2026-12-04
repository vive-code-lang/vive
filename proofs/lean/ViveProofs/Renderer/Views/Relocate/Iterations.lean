-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.Cycle

/-! A prefix of complete transfers in the ordinary cycle. Each
    iteration takes seven label transitions. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

variable {w : C.Views.Worker} {p : Plan} {c : Check w p} {s : C.Views.Slots} {j : Job} {m : Heap}
variable (a : Inputs c j s)
include a

theorem iterations (room : Room j) (k : Nat) (le : k ≤ j.laps.toNat) (ran : j.history m k = some o) :
    Steps c s (7*k) .test (frame j 0 (previous c s)) m .test (cursor c s j k o) o.heap := by
  induction k generalizing o with
  | zero => cases Option.some.inj ran; exact .stop
  | succ k ih =>
    obtain ⟨before,was,step_⟩ := Option.bind_eq_some.mp ran
    obtain ⟨x,read,tail⟩ := Option.bind_eq_some.mp step_
    obtain ⟨next,write,e⟩ := Option.bind_eq_some.mp tail
    cases Option.some.inj e
    have path := ih (by omega) was
    have turn := cycle a (last:=valueOf c s before) room (show k < j.laps.toNat by omega) read write
    rw [show 7*(k+1) = 7+7*k by omega]
    exact path.then_ turn
end ViveProofs.Renderer.Views.Relocate
