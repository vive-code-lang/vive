-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Entry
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
  ForEntry files name fun p => ∃ c : Verdict p name, c.profile = profile

def certifyFiles (files : Vive.Source.Files) (name : String) : Result {profile // Verified files name profile} := do
  let ⟨program,loaded⟩ ← Result.attach (Vive.Compiler.fromFiles files)
  let ⟨(p,deps),roots⟩ ← Result.attach (program.prepareRoots name)
  let cert ← certify p name
  return ⟨cert.profile,program,p,deps,loaded,roots,cert,rfl⟩

end ViveProofs.Concurrency.WorkerProgress
