-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Declarations.Linked
import ViveProofs.Concurrency.Locking.Service

/-! # Lock counts for recursive tasks

    The source reader verifies a finite closure of caller, return
    and worker lock states. Its certificate proves the host account
    from local transfers, zero remaining locks after a return, and
    service on a stock or recurrent clock. A pending poll can wait
    only on an acquisition while some lock is held. -/
namespace ViveProofs.Concurrency.Locking
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

def certify (p : Checked) (name : String) : Result (Plan p name) := do
  let locks ← Locking.check p name
  let worker ← External.certify p.declarations p name
  return ⟨worker,locks⟩

def Verified (files : Vive.Source.Files) (name : String) :=
  ∃ program p deps, Vive.Compiler.fromFiles files = .ok program ∧
    program.prepareRoots name = .ok (p,deps) ∧ Nonempty (Plan p name)

def certifyFiles (files : Vive.Source.Files) (name : String) : Result (PLift (Verified files name)) :=
  match loaded : Vive.Compiler.fromFiles files with
  | .error why => .error why
  | .ok program =>
    match roots : program.prepareRoots name with
    | .error why => .error why
    | .ok (p,deps) => do
      let plan ← certify p name
      return ⟨program,p,deps,loaded,roots,⟨plan⟩⟩

end ViveProofs.Concurrency.Locking
