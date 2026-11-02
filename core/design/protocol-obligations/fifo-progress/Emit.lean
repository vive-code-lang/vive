-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Progress
import Vive.Compiler.Scheduler
import Vive.Compiler.ServiceC

namespace FifoProgress
open Vive

def Verdict.describe (n : Nat) : Verdict → String
  | .bounded => s!"bounded within {n} turns"
  | .wait w => s!"wait at proc {w.proc} pc {w.pc}, prefix {w.choices}"
  | .inconclusive => "inconclusive"

/-- The certificate names the graph passed to ordinary service emission. -/
structure Client where
  graph : Core.Checked
  model : Vive.Model.Scheduler.Checked
  projected : Compiler.Scheduler.certify graph = some model
  entry : Vive.Model.Scheduler.Executable model

def Client.prepare (graph : Core.Checked) : Frontend.Result (Option Client) := do
  match h : Compiler.Scheduler.certify graph with
  | none => return none
  | some model => return some ⟨graph,model,h,← Vive.Model.Scheduler.checkExecutable model⟩

def Client.code (c : Client) : Frontend.Result String :=
  C.TranslationUnit.render <$> Compiler.Service.executable c.graph

/-- Require bounded return before rendering C for this same checked executable. -/
def emitBounded (c : Client) (n : Nat) : Frontend.Result String :=
  match check c.model c.entry n with
  | .bounded => c.code
  | other => .error (other.describe n)

theorem emitBounded_ok {c : Client} {n : Nat} {code : String} :
    emitBounded c n = .ok code ↔ check c.model c.entry n = .bounded ∧ c.code = .ok code := by
  cases h : check c.model c.entry n <;> simp [emitBounded,h]

/-- Successful output inherits the source machine's turn bound. The C text is
    exactly the existing native emitter's output by `emitBounded_ok`. -/
theorem emitted_returns {c : Client} {n : Nat} {code : String}
    (emitted : emitBounded c n = .ok code) (id : Nat) (ts : List (Language.Turn Standard.Event))
    (enough : n ≤ ts.length) :
    ∃ ok x h, Language.run (Standard.runtime 1 Standard.ticket) c.model.image
      (.active c.entry.mainId 0 (c.entry.initial id)) c.entry.shared ts = some (.returned ok x,h) :=
  checked_bound (emitBounded_ok.mp emitted).1 id ts enough

end FifoProgress

#print axioms FifoProgress.emitBounded_ok
#print axioms FifoProgress.emitted_returns

