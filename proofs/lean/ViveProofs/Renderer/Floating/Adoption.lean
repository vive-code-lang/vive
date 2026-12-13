-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Worker.Body
import Vive.C.Floating.Worker

/-!
# Interpreting an integer C worker with the mixed machine

The scalar worker grammar resolves physical control labels, nested
loops and scoped operand snapshots. Its blocks can be imported
into a mixed worker after resolution. The local status, including
undefined evaluation, and the physical store after every local step
are identical in the two machines.
-/

namespace ViveProofs.Renderer.Floating

open Vive.C
open Vive.C.Floating (Worker Platform adapt adopted)
open Vive.C.Scalar (Address Exit Status)

private theorem mapped (blocks : List (String × Scalar.Block)) (label : String) :
    (blocks.map fun (tag,b) => (tag,adapt b)).lookup label = (blocks.lookup label).map adapt := by
  induction blocks with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨tag,b⟩ := pair
    cases eq : label == tag <;> simp [List.lookup,eq,ih]

theorem adopted_fetch (w : Scalar.Worker) (label : String) : (adopted w).fetch label = (w.fetch label).map adapt :=
  mapped w.blocks label

private def finish : Option Exit → Status
  | none => .undefined
  | some x => .running x

private theorem use_fragment (w : Worker) (host : Platform) (addr : Address) (s : Exit) (f : Scalar.Fragment)
    (hit : w.fetch s.label = some (adapt (.transfer f))) : w.step host addr s = finish (f.exec addr s.store) := by
  simp only [adapt] at hit
  unfold Vive.C.Floating.importFragment at hit
  split at hit <;> simp only [Worker.step,hit] <;> try rfl
  case h_2 _ t label next | h_4 _ t label _ _ next =>
    cases val : t.eval ((Scalar.State.enter [] s.store).lookup addr) with
    | none => simp [finish,Floating.redirect,Floating.Fragment.exec,Scalar.Fragment.exec,Scalar.executeWith,Scalar.Action.exec,val]
    | some num =>
      by_cases zero : num.val = 0 <;>
        simp [finish,Floating.redirect,Floating.Fragment.exec,Floating.Formula.eval,Scalar.Fragment.exec,Scalar.executeWith,Scalar.Action.exec,val,zero] <;> rfl

theorem fragment_step (hit : w.fetch label = some (Floating.importFragment f))
    (done_ : f.exec addr store = some next) : (w : Worker).step host addr ⟨label,store⟩ = .running next := by
  rw [use_fragment _ _ _ _ _ hit,done_]
  rfl

theorem adopted_step (w : Scalar.Worker) (host : Platform) (addr : Address) (s : Exit) :
    (adopted w).step host addr s = w.step addr s := by
  have hit := adopted_fetch w s.label
  cases h : w.fetch s.label with
  | none => simp [Worker.step,Scalar.Worker.step,hit,h]
  | some b =>
    rw [h] at hit
    change (adopted w).fetch s.label = some (adapt b) at hit
    cases b with
    | call | ret => simp [Worker.step,Scalar.Worker.step,hit,h,adapt]
    | transfer f =>
      rw [use_fragment _ _ _ _ _ hit,Scalar.Worker.step,h]
      rfl

end ViveProofs.Renderer.Floating
