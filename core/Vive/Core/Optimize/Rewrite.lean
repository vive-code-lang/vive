-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.DeferredIndex
import Vive.Core.Optimize.Access
import Vive.Core.Optimize.PredicateBranches
import Vive.Core.Optimize.Options
import Vive.Core.Optimize.ContextCalls
import Vive.Core.Optimize.Calls
import Vive.Core.Optimize.EffectSummary
import Vive.Core.Optimize.Borrows
import Vive.Core.Optimize.FixedScalars

/-! Reference admission and native planning share the graph through call
specialization. Worker bounds and target schedules are computed downstream. -/
namespace Vive.Core.Optimizer

def retainedInputs (graph : Checked) : InputPlan :=
  if graph.procs.any (fun q => q.code.any (fun i => i matches .step (.call ..) ..)) then InputPlan.analyze graph else {}

inductive RewriteStage where
  | input | borrows | constants | accesses
  deriving BEq

def RewriteStage.parse? : String → Option RewriteStage
  | "input" => some .input | "borrows" => some .borrows | "constants" => some .constants
  | "accesses" => some .accesses | _ => none

def lowerAccesses (q : CheckedProc) (inputs : InputPlan) (effects : EffectPlan) : CheckedProc := Id.run do
  let some flow := q.graph.flow.get.toOption | return q
  if flow.calls.isEmpty then return q
  let arms := deferredIndex fun _ => Parallel.workerCalls q
  let mut code := q.code
  let mut changed := false
  for h : pc in [:q.code.size] do
    let .step (.call name [] args []) yes no := q.code[pc] | continue
    let some r := effects.exactAccess? name | continue
    if arms.get.contains pc then continue
    let some op := r.apply args | continue
    code := code.set! pc (.step op yes no)
    changed := true
  return if changed then q.withCode code (inputs.getD · []) else q

/-- A probe stops at the same rewrite boundary used by ordinary compilation.
    The default path retains only the current graph. -/
def rewriteThrough (q : CheckedProc) (inputs : InputPlan) (effects : EffectPlan)
    (o : Options) (stage := RewriteStage.accesses) : Result CheckedProc := do
  if stage == .input then return q
  let stable? := effects.stableFields? q.decl.name
  let q := if o.borrows then
    Borrows.lower q inputs (fun name => effects.summary name) stable?
    else q
  if stage == .borrows then return q
  let q := if o.constants then PredicateBranches.lower (constants q inputs stable?) (inputs.getD · []) else q
  if stage == .constants then return q
  if o.accesses then
    let q := FixedScalars.lower q (inputs.getD · [])
    simplifyAccesses (lowerAccesses q inputs effects) inputs effects
  else prune q

structure CallStage where
  called : CallPlan
  choices : Std.HashMap String ContextCalls.Choice

def throughCalls (graph : Checked) (root : String) (freshBanks : Bool) (options : Options)
    (ctx : EffectContext := {}) : Result CallStage := do
  let retained := retainedInputs graph
  let effects := EffectPlan.build graph retained ctx
  let procs ← graph.procs.mapM fun q => rewriteThrough q retained effects options
  let rewritten := {graph with procs}
  let specialized := if options.contexts then ContextCalls.prepare rewritten root retained else ⟨rewritten,{}⟩
  let called ← calls specialized.graph root freshBanks
  return ⟨called,specialized.choices⟩

end Vive.Core.Optimizer
