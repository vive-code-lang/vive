-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Runtime.Observation
import Vive.C.Service.Frame

/-!
# Raw transaction globals in the closed C service

The runtime retains a 32-bit application count and a pointer to
a static receipt string. Delivery and acknowledgement are distinct
inputs to a submission. A later reconcile consults the count, and
finish documents the decision in the report.
-/
namespace Vive.C.Service.Runtime.Transaction

open Vive.Runtime.Service (RunOptions)

inductive Input where
  | cancel | delivered | ack
  deriving Repr, DecidableEq

def Input.read (cfg : RunOptions) : Input → Bool
  | .cancel => cfg.cancel
  | .delivered => cfg.deliver
  | .ack => cfg.ack

inductive Call where
  | poll
  | submit
  | reconcile
  | abandon
  | finish (accepted : Bool)
  deriving Repr, DecidableEq

def Call.touches : Call → Bool
  | .submit | .reconcile | .finish .. => true
  | _ => false

structure State where
  applied : UInt32 := 0
  receipt : Option String := none
  deriving Repr, DecidableEq

def snapshot (libs : Libraries) : State := ⟨libs.applied,libs.receipt⟩

structure Kernel where
  veto : Input
  increment : Input
  first : Input
  second : Input
  finished : String
  aborted : String
  id_ : Option Nat
  deriving Repr, DecidableEq

def Kernel.standard (observe : Bool) : Kernel :=
  ⟨.cancel,.delivered,.delivered,.ack,"finish","abort",if observe then some 17 else none⟩

def Kernel.invoke (k : Kernel) (cfg : RunOptions) (s : State) : Call → Option Bool × State
  | .poll => (some (!(k.veto.read cfg)),s)
  | .submit =>
    let state := if k.increment.read cfg then {s with applied := s.applied + 1} else s
    (some (k.first.read cfg && k.second.read cfg),state)
  | .reconcile => (some (s.applied != 0),s)
  | .abandon => (some true,s)
  | .finish ok => (none,{s with receipt := some (if ok then k.finished else k.aborted)})

def Kernel.report (k : Kernel) (s : State) : Option TransactionReport :=
  k.id_.map fun key => ⟨s.applied.toNat,s.receipt.toList.map (key,·)⟩

end Vive.C.Service.Runtime.Transaction
