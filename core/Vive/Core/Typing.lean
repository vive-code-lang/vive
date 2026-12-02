-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow
import Vive.Core.Check.Capabilities
import Vive.Core.Typing.Consequences

namespace Vive.Core.Typing

/-- Inference proposes annotations. The decision procedure can also consume
    explicit frames without invoking inference or trusting its result. -/
def annotate (p : Checked) : Except Failure Notes := do
  let source : Program := { records := p.records, procs := p.procs.map (·.decl) }
  let noErr := p.withoutErr
  let scheduled := protocols p
  -- Reached follows the named graph. The caller selects concrete instances
  -- before certification when these can have different effects.
  let faulty ← ({p with methods := []}).faultingProcs.mapError (Failure.mk "" none)
  let plan := CallFrame.infer p
  let mut notes := {plan,faulty := Std.HashSet.ofList faulty : Notes}
  let mut required := []
  let mut aliases := []
  for q in p.procs do
    if scheduled then
      let held ← (Capabilities.states p faulty q).mapError (Failure.mk q.decl.name none)
      notes := {notes with grants := notes.grants.insert q.decl.name held}
    let g := env p q.decl notes.plan
    required := declaredUses g ++ required
    for i in q.decl.requiredReadOnly do
      if (g.ty i).isScalar then aliases := (q.decl.name,i) :: aliases
    unless body q do continue
    let states ← (Check.flowStates source q.decl q.code noErr plan).mapError (Failure.mk q.decl.name none)
    let facts := VacantSuffix.analyze q.code plan
    let points := states.mapIdx fun pc context =>
      context.map fun f => Point.mk f (facts.bind fun c => (c.states[pc]?).join.join)
    notes := {notes with frames := notes.frames.insert q.decl.name points}
    for (ann,pc) in points.toList.zipIdx do
      if ann.isSome then
        let ins := q.code[pc]!
        required := needs g notes q pc ins ++ required
        aliases := repeated ins ++ aliases
  let expanded ← (Analysis.Reachable.reachableFromRoots required fun (kind,t) =>
    .ok (((kind.children p.records t).getD []).map (kind,·))).mapError (Failure.mk "" none)
  let indexed := p.proceduresByName
  let active := notes.active
  let shared ← (Analysis.Reachable.reachableFromRoots aliases fun (name,i) =>
    .ok (indexed[name]?.toList.flatMap fun q => q.code.toList.zipIdx.flatMap fun (ins,pc) =>
      if active name pc then forwards i ins else [])).mapError (Failure.mk "" none)
  return {notes with permissions := Std.HashSet.ofList expanded, shared := Std.HashSet.ofList shared}

def certify (p : Checked) (root : String) : Except Failure { notes // WellTyped p root notes } := do
  let notes ← annotate p
  match ok : check p root notes with
  | .error err => throw err
  | .ok () => return ⟨notes,check_iff.mp ok⟩

end Vive.Core.Typing
