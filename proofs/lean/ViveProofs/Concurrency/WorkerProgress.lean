-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.WorkerProgress.Service

/-! # Certifying service at a worker entry

    The source reader returns an explicit service profile backed
    by a proof for the graph prepared by the compiler. It can
    also report a concrete stranded execution at a service entry.
    The environment assumptions are given by Plan.requires. -/
namespace ViveProofs.Concurrency.WorkerProgress
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

export WorkerService (Profile Stranded Verdict exhibit strand? certify)

def Verified (files : Vive.Source.Files) (name : String) (profile : Profile) :=
  ∃ program p deps, Vive.Compiler.fromFiles files = .ok program ∧
    program.prepareRoots name = .ok (p,deps) ∧ ∃ c : Verdict p name, c.profile = profile

def certifyFiles (files : Vive.Source.Files) (name : String) : Result {profile // Verified files name profile} :=
  match loaded : Vive.Compiler.fromFiles files with
  | .error why => .error why
  | .ok program =>
    match roots : program.prepareRoots name with
    | .error why => .error why
    | .ok (p,deps) => do
      let cert ← certify p name
      return ⟨cert.profile,program,p,deps,loaded,roots,cert,rfl⟩

end ViveProofs.Concurrency.WorkerProgress
