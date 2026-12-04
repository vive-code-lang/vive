-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Managed.Symbolic.Through
import Vive.C.Service.Body.Objects.Arrays

namespace Vive.C.Objects.Managed.Symbolic
open Service.Body
open Service.Body.Objects
open Storage (Types Location Data)

theorem field : Through id (fieldValue ts w obj key) (fieldValue ts (fill e w) obj key) :=
  Through.static fun _ => load_to

theorem reclaim_to : Through (fill e) (reclaim w id_) (reclaim (fill e w) id_) := by
  cases id_
  · exact Through.returns rfl
  · unfold reclaim
    apply Through.static
    intro _
    apply Through.returns
    rfl

theorem previous_same : previous ts kind (fill e w) init elem = previous ts kind w init elem := rfl

local macro "array_step" : tactic => `(tactic|
  first
    | with_reducible assumption
    | with_reducible exact store_to
    | with_reducible exact load_to
    | with_reducible exact reclaim_to
    | with_reducible exact field
    | with_reducible apply Through.failed
    | with_reducible apply Through.refl
    | with_reducible apply Through.returns <;> rfl
    | with_reducible apply Through.static
    | with_reducible apply Through.bind field
    | with_reducible apply Through.bind reclaim_to
    | with_reducible apply Through.bind store_to
    | with_reducible apply Through.bind load_to
    | with_reducible intro x
    | simp only [id]
    | split)

theorem dispose_to : Through (fill e) (disposeArray ts kind w ptr) (disposeArray ts kind (fill e w) ptr) := by
  simp only [disposeArray]
  repeat' array_step

theorem answer_to : Through (last e) (answer w ok) (answer (fill e w) ok) := by
  apply Through.returns
  rfl

theorem resize_to : Through (last e) (resize ts w allow kind mode args vs)
    (resize ts (fill e w) allow kind mode args vs) := by
  simp only [resize,previous_same,regions,bind_pure,pure_bind]
  repeat' first
    | with_reducible exact answer_to
    | with_reducible apply Through.bind answer_to
    | with_reducible apply Through.bind dispose_to
    | array_step
  all_goals
    apply Through.static
    intro v
    apply Through.bind store_to
    intro w
    exact answer_to

end Vive.C.Objects.Managed.Symbolic
