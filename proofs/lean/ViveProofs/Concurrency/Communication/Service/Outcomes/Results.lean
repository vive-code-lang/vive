-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Service.Outcomes.Check

/-!
# Exact responses under worker scheduling

The source interpreter and the parsed C service admit precisely
the same finite observations. The checker returns a finite cover;
an available source completion implies eventual admissible native
completion under recurrent selection.
-/
namespace ViveProofs.Concurrency.Communication.Service.Outcomes

open Vive.Core Reference Interleaving
open Vive.Compiler.Service
open Vive.Runtime.Service (RunOptions)
open Interference.Full (Stock)

open Vive.Compiler.Service.Worker (Backend)
open Vive.C.Service.Body.Scheduling (Profile Recurrent Prompt)
variable {c : Product p trusted opts} {model : Backend} {profile : Profile}

namespace Certificate
variable (cert : Certificate c model profile)

theorem same : cert.forward.target.Permits cfg r ↔ cert.forward.source.Permits cfg r :=
  ⟨cert.forward.refines,Included.permits cert.backward⟩

def values (cfg : RunOptions) := cert.forward.source.observed cert.forward.samples cfg

theorem source : cert.forward.source.Permits cfg r ↔ r ∈ cert.values cfg := by
  constructor
  · intro hit
    exact (cert.forward.evidence.works cfg).member (Included.permits cert.backward hit)
  · exact cert.forward.source.realizes

theorem native : cert.forward.target.Permits cfg r ↔ r ∈ cert.values cfg := cert.same.trans cert.source

theorem completes (one : cert.forward.source.Permits cfg v) (fair : Recurrent ticks) :
    ∃ r, cert.forward.source.Permits cfg r ∧ ∃ d, (Prompt ticks → d ≤ cert.forward.budget) ∧
      ∀ k ≥ d, Worker.target (cert.forward.target.driver ticks) cert.forward.body cfg k = .ok (some r) :=
  cert.forward.completes (List.ne_nil_of_mem (cert.source.mp one)) fair


/-- Link the observation sets to the actual selected service and the
    parsed bodies of its emitted translation unit. -/
theorem generated (cap : Certificate c) (exec_ : observe || Vive.Compiler.Service.selected p) :
    p.reachable "main" = .ok c.graph ∧ Vive.Compiler.executable p observe generationPolicy trusted opts = .ok c.unit ∧
    cap.forward.text ∈ c.unit.definitions ∧
    ∀ cfg r, cap.forward.source.Permits cfg r ↔
      ∃ ticks n, Worker.target (Worker.actual (Worker.orderAt .effect ticks) c.unit) cap.forward.body cfg n = .ok (some r) :=
  ⟨c.reached,c.executable exec_,cap.forward.toImage.definition,fun _ _ => cap.same.symm⟩

end Certificate

end ViveProofs.Concurrency.Communication.Service.Outcomes
