-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CallEffects.Sources
import Vive.Core.Parallel.Site

namespace Vive.Core.Spawn

def direct (q : CheckedProc) :=
  q.decl.spawn? == some true || Parallel.hasGate q || q.decl.body.any (·.requiresSpawn)

def roots (p : Checked) := p.procs.filterMap fun q => if direct q then some q.decl.name else none

/-- A declaration can require authority even if its current implementation
    never launches. Dispatch, callbacks and ordinary calls all convey it. -/
def required (p : Checked) : Result (List String) := do
  let start := roots p
  if start.isEmpty then return []
  let bindings := (CallPolicy.Methods.collect p.methods).2
  let (_,edges) ← CallPolicy.collect (fun _ s => pure s) p.procs () bindings
  dependents edges start

def check (p : Checked) : Result Unit := do
  let names ← required p
  if names.isEmpty then return
  let needed := Std.HashSet.ofList names
  let some q := p.procs.find? fun q =>
    !q.decl.spawn?.getD q.decl.isPrivate && needed.contains q.decl.name | return
  throw (s!"{q.decl.location}: S_EFFECT: '{q.decl.sourceName}' requires " ++ "!{spawn}")

end Vive.Core.Spawn
