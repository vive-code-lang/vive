-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking
import ViveProofs.Concurrency.Blocking.Delegation.Origins
import ViveProofs.Concurrency.Blocking.Delegation.Service

/-! # A source certificate for delegated channels

    The reader infers a name for a transmitted buffer from
    its sender, checks that name in the reachable network
    and uses it in the receiver's continuation. The scheduler
    theorem derives the identity from physical payload custody. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

namespace Delegation
open Effects.Control (Contracts Handles Thread)
open Reference.Interleaving
def agreeing (origins : List (String × Control.Name)) :=
  origins.filter fun (label,entry) => entry != .opaque && origins.all (fun (other,n) => label != other || n == entry)

def carrying (base : Contracts) (entries : List (String × Control.Name)) := {base with batches := some entries}

structure Certificate (p : Checked) (name : String) (base : Contracts := Proc.providerEffect) where
  names : List (String × Control.Name)
  plan : Blocking.Plan p name (contracts := carrying base names)

def certify (p : Checked) (name : String) (base : Contracts := Proc.providerEffect) : Result (Certificate p name base) := do
  let names := agreeing (← candidates p name base)
  let plan ← Blocking.certify p name (carrying base names)
  return ⟨names,plan⟩

def Verified (files : Vive.Source.Files) (name : String) (base : Contracts := Proc.providerEffect) :=
  ∃ program p deps, Vive.Compiler.fromFiles files = .ok program ∧
    program.prepareRoots name = .ok (p,deps) ∧ Nonempty (Certificate p name base)

def certifyFiles (files : Vive.Source.Files) (name : String) (base : Contracts := Proc.providerEffect) :
    Result (PLift (Verified files name base)) :=
  match loaded : Vive.Compiler.fromFiles files with
  | .error why => .error why
  | .ok program =>
    match roots : program.prepareRoots name with
    | .error why => .error why
    | .ok (p,deps) => do
      let cert ← certify p name base
      return ⟨program,p,deps,loaded,roots,⟨cert⟩⟩
end Delegation

end ViveProofs.Concurrency.Blocking
