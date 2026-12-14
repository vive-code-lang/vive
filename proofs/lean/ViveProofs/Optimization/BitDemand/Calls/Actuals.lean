-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Calls.Policy

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

open SSA (Binding)
open Worklist (Request binding observed Solution received)

private def record (b : Binding) : StateM (List Request) Binding := fun old => (b,old ++ binding b all)

private theorem written (args : List Binding) (old : List Request) :
    (args.mapM record) old = (args,old ++ args.flatMap (binding · all)) := by
  induction args generalizing old with
  | nil => simp [pure,StateT.pure]
  | cons x xs ih =>
    rw [List.mapM_cons]
    simp [bind,StateT.bind,pure,StateT.pure,record,ih,List.append_assoc]

private theorem observed_call (args : List Binding) : observed (.call name [] args []) = args.flatMap (binding · all) := by
  change ((args.mapM record) []).2 = _
  rw [written,List.nil_append]

private theorem listed {xs : List α} {i : Nat} (hit : xs[i]? = some b) : (b,i) ∈ xs.zipIdx := by
  apply List.mem_of_getElem? (i := i)
  simp [hit]

/-- Opaque callees require all bits. A direct known callee supplies
its propagated formal masks in order. -/
theorem Policy.accepts (p : Policy) (h : Solution c p.inputs cap d cache)
    (at_ : Calling c.p name args) (arg : args[i]? = some b) : Within (p.entry name i) (received d b) := by
  obtain ⟨site,in_,u,v,ins⟩ := at_
  unfold entry
  cases given : p.inputs[name]? with
  | some m => exact h.call in_ ins given (listed arg)
  | none =>
    have see := h.atSite in_
    simp only [Worklist.initial,ins,Worklist.roots,Vive.Core.BitDemand.roots,given,observed_call] at see
    exact Worklist.serves_binding.mp (fun _ m => see _ (List.mem_flatMap.mpr ⟨b,List.mem_of_getElem? arg,m⟩))

end ViveProofs.Optimization.BitDemand.Calls
