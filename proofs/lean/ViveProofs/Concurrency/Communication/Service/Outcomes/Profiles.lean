-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Service.Outcomes.Collect
import Vive.Compiler.Service.Trace

/-!
# Covering every launch option during source exploration

For a fixed candidate set, the worker questions in one frontier
determine the exact next frontier. Split only the unresolved flags
or allocation denials.
-/
namespace ViveProofs.Concurrency.Communication.Service.Outcomes

open Vive.Core Reference Interleaving
open Vive.Compiler.Service
open Vive.Runtime.Service (RunOptions)
open Interference.Full (Stock)

def tests (x : Input Bool) (ss : List Stock) := ss.flatMap (questions x)

theorem same_layer (ready : Launch.Ready scope (tests x ss)) (ok : scope.has cfg) :
    layer x cfg ss = layer x scope.value ss := by
  induction ss with
  | nil => rfl
  | cons s rest ih =>
    have head : Launch.Ready scope (questions x s) := fun k h => ready k (List.mem_append_left _ h)
    have tail : Launch.Ready scope (tests x rest) := fun k h => ready k (List.mem_append_right _ h)
    simp only [layer,same head ok,ih tail]

private def loop (x : Input Bool) (finish : Launch.Continue domain f goal)
    (fuel : Nat) (ss : List Stock) (s : Launch.Domain) (sub : Launch.Domain.Refines s domain)
    (valid : ∀ cfg, s.has cfg → f cfg = check x cfg fuel ss) : Launch.Build s goal :=
  match fuel,ss with
  | _,[] => finish s true sub (by simpa [Launch.Fixed,check] using valid)
  | 0,_::_ => finish s false sub valid
  | k+1,t::rest => Launch.resolve s (tests x (t::rest)) fun part smaller known =>
      let small := fun cfg ok => sub cfg (smaller cfg ok)
      match shifted : layer x part.value (t::rest) with
      | none => finish part false small fun cfg ok => by
          simp only [valid cfg (smaller cfg ok),check,same_layer known ok,shifted,Option.any]
      | some children => loop x finish k children part small fun cfg ok => by
          simp only [valid cfg (smaller cfg ok),check,same_layer known ok,shifted,Option.any]

def scan (x : Input Bool) (fuel : Nat) (s : Launch.Domain)
    (done : Launch.Continue s (fun cfg => check x cfg fuel [x.initial]) f) : Launch.Build s f :=
  loop x done fuel [x.initial] s (fun _ h => h) (fun _ _ => rfl)

end ViveProofs.Concurrency.Communication.Service.Outcomes
