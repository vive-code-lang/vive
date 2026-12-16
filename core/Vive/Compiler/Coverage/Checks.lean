-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Declarations
import Vive.Core.KeyLower
import Vive.Core.Effects.Control

/-! Typing and wait queries inspect the checked graph without reading
    source interpretations, C products or library certificates. -/
namespace Vive.Compiler.Coverage
open Core ProofReport JsonOutput

/-- Replay the checked instructions independently of the admission analysis.
    Imported wait summaries may suffice for admission without proving a body. -/
def interaction (graph : Checked) (root : String) : Value :=
  -- Without providers, identity histories cannot distinguish any waits.
  let trackNames := graph.procs.any (·.decl.nativeLeaf.isSome)
  match Core.Effects.Control.certify graph root {effect := Proc.providerEffect, trackNames} with
  | .error reason => unsupported graph root none reason
  | .ok _ => proved
      ["Vive.Core.Effects.Control.Execution.start","Vive.Core.Effects.Control.Execution.checkedStep",
       "Vive.Core.Effects.Control.Execution.enter","Vive.Core.Effects.Control.Execution.denied",
       "Vive.Core.Effects.Control.Execution.bank",
       "Vive.Core.Effects.Control.Execution.dispatch","Vive.Core.Effects.Control.Execution.join",
       "Vive.Core.Effects.Control.Execution.callback","Vive.Core.Effects.Control.Execution.reply",
       "Vive.Core.Effects.Control.Execution.exit","Vive.Core.Effects.Control.identifies",
       "Vive.Core.Effects.Control.Execution.no_deadlock","Vive.Core.Effects.Progress.lock_order_steps",
       "Vive.Core.Effects.Progress.channel_order"]
      ["No unfinished interleaving can consist entirely of disabled provider waits and pending joins",
       "Handle identities and wait modes agree with the actual inputs. Every lock dependency increases in rank",
       "Consecutive interaction states with a blocked channel decrease in rank. Local steps may stutter"]
      ["Resolved procedures and typed inputs, including field counts at unpack",
       "Distinct live identities denote distinct valid resources. No ambient held locks. Private fresh resources and providers honoring modeled identities, waits and staged exits",
       "No guarantee of fairness, termination, or external service progress"]

def waits (p : Checked) (name : String) : Result Value := do
  let (graph,_) ← p.prepareRoots name
  return interaction graph name

inductive CheckQuery where
  | typing
  | waits (name : String)

def CheckQuery.parse? : List String → Option CheckQuery
  | ["--typing"] => some .typing
  | [name,"--waits"] => some (.waits name)
  | _ => none

def CheckQuery.run (query : CheckQuery) (p : Checked) (resolve : String → Result String) : Result Value :=
  match query with
  | .typing => pure (declaredTyping p)
  | .waits name => do Coverage.waits p (← resolve name)

end Vive.Compiler.Coverage
