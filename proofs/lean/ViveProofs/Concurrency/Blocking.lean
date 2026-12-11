-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Linked
import ViveProofs.Concurrency.Entry
import ViveProofs.Concurrency.Blocking.Supplement

/-! # Deadlock freedom for a compiled worker entry

    Pair the physical worker certificate with the instruction-level
    wait analysis. For a source accepted by this reader, Plan.offers
    applies after any finite schedule of replies that respect their
    ownership and interaction contracts. Plan.no_deadlock additionally
    uses the actual provider's availability at the next invocation. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

def certify (p : Checked) (name : String) (contracts : Effects.Control.Contracts := Proc.providerEffect) : Result (Plan p name (contracts := contracts)) := do
  let effects ← Effects.Control.certify p name contracts
  let worker ← External.certify p.declarations p name
  return ⟨worker,effects⟩

def Verified (files : Vive.Source.Files) (name : String) (contracts : Effects.Control.Contracts := Proc.providerEffect) :=
  ForEntry files name fun p => Nonempty (Plan p name (contracts := contracts))

def certifyFiles (files : Vive.Source.Files) (name : String) (contracts : Effects.Control.Contracts := Proc.providerEffect) : Result (PLift (Verified files name contracts)) :=
  certifyEntry files name fun p => certify p name contracts

end ViveProofs.Concurrency.Blocking
