-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Service.Outcomes.Results
import Vive.Compiler.Service.Worker.Outcomes.Startup

/-!
# The exact response set under startup alternatives

The source ranges over both fixed admission policies and all
schedules. The parsed native service ranges over all finite
prefixes with independent creation outcomes. Their completed
service answers form the same set. Required creation failures
have the separately identified process status 70.
-/
namespace ViveProofs.Concurrency.Communication.Service.Outcomes

open Vive.Core Reference Interleaving
open Vive.Compiler.Service
open Vive.Runtime.Service (RunOptions)
open Vive.Compiler.Service.Worker (Backend backend)
open Vive.C.Service.Body.Scheduling (Profile Recurrent Prompt driver)
open Vive.C.Service.Body.Scheduling.Starting (Supplied)

abbrev Independent (c : Product p trusted opts) (model : Backend := backend c.unit)
    (profile : Profile := .fine) := Certificate c model profile .either

namespace Independent
variable {c : Product p trusted opts} {model : Backend} {profile : Profile}
variable (cert : Independent c model profile)

theorem same : cert.forward.target.Creates cfg r ↔ ∃ b, cert.forward.source.Permits cfg r b := by
  constructor
  · exact Worker.Outcomes.Independent.refines cert.forward
  · intro out
    exact cert.forward.target.creation.mp (cert.backward.permits out)

def values (cfg : RunOptions) := cert.forward.source.observed cert.forward.samples cfg .either

theorem source : (∃ b, cert.forward.source.Permits cfg r b) ↔ r ∈ cert.values cfg := by
  constructor
  · intro hit
    exact (cert.forward.evidence.works cfg).member (cert.backward.permits hit)
  · exact cert.forward.source.realizes

theorem native : cert.forward.target.Creates cfg r ↔ r ∈ cert.values cfg := cert.same.trans cert.source

theorem completes {pick : Vive.C.Service.Body.Scheduling.Starting.Decisions} (one : cert.forward.source.Permits cfg v b) (fair : Recurrent (Prod.fst ∘ pick))
    (given : Supplied model.defs cfg cert.forward.body pick profile.granularity) :
    ∃ r adm, cert.forward.source.Permits cfg r adm ∧ ∃ d, (Prompt (Prod.fst ∘ pick) → d ≤ cert.forward.budget) ∧
      ∀ k ≥ d, Worker.target (cert.forward.target.choosing pick) cert.forward.body cfg k = .ok (some r) :=
  Worker.Outcomes.Independent.completes cert.forward (List.ne_nil_of_mem (cert.source.mp ⟨b,one⟩)) fair given

theorem generated (cap : Independent c) (exec_ : observe || Vive.Compiler.Service.selected p) :
    p.reachable "main" = .ok c.graph ∧ Vive.Compiler.executable p observe generationPolicy trusted opts = .ok c.unit ∧
    cap.forward.text ∈ c.unit.definitions ∧
    ∀ cfg r, (∃ b, cap.forward.source.Permits cfg r b) ↔
      ∃ pick n, Worker.target (Worker.actual (fun defs => driver defs pick .effect) c.unit) cap.forward.body cfg n = .ok (some r) :=
  ⟨c.reached,c.executable exec_,cap.forward.toImage.definition,fun _ _ => cap.same.symm⟩

end Independent

end ViveProofs.Concurrency.Communication.Service.Outcomes
