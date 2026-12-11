-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Fusion
import Vive.Core.Native.ScalarC.Group
import Vive.Core.Native.ViewC.Group.Discovery

/-! Reconstruct the branch region represented by a single assignment in
an emitted C worker. The matching rules verify the resulting expression
against the parsed block and replay the source arm. -/

namespace Vive.Compiler.Rendered.Literals
open Core Native.ScalarC Vive.C.Scalar

private def offer (q : CheckedProc) : Instr → Option Instr
  | .step (.cmp fn a b) y n => (LiteralBranches.find? q y n).map fun sel => Optimization.selected sel fn a b
  | _ => none

def assignments (q : CheckedProc) (written : Nat → Bool) : Option CheckedProc := Id.run do
  let mut code := q.code
  let mut changed := false
  for h : pc in [:q.code.size] do
    if let some ins := offer q q.code[pc] then
      if written pc then
        code := code.set! pc ins
        changed := true
  return if changed then some (q.withCode code) else none

private def written (w : Worker) (pc : Nat) := ((w.fetch (C.label pc)).bind Workers.assigned).isSome

private def viewWrites (w : C.Views.Worker) : Nat → Bool :=
  let labels := Std.HashSet.ofList <| w.blocks.filterMap fun (l,b) =>
    match b with
    | .assign .. => some (C.Views.Control.name l)
    | _ => none
  fun pc => labels.contains (C.label pc)

/-- Delay parsing until literal or decision recovery needs the definitions. -/
def scalarWorkers (unit : C.TranslationUnit) : Thunk (Worker.Index unit.definitions) :=
  .mk fun _ => DefinitionIndex.prepare Parser.parseWorker unit.definitions

private def symbols (p : Checked) (name symbol : String) (unit : C.TranslationUnit)
    (index : Worker.Index unit.definitions) : List (String × (Nat → Bool)) :=
  match Group.gather p unit.definitions name symbol index with
  | .ok members => members.map fun x => (x.key.1,written x.worker)
  | .error _ =>
    let skip := fun callee => (p.findProc? callee).any (·.decl.nativeLeaf.isSome)
    match Native.ViewC.Group.members p unit.definitions (name,symbol) skip with
    | .ok members => members.map fun x => (x.key.1,viewWrites x.worker)
    | .error _ => (index.get (·.name) symbol).toList.map fun w => (name,written w)

-- The optimizer fills dead program counters with refusal returns.
-- Recover a total worker when its emitted branches cannot reach any.
private def total (q : CheckedProc) : CheckedProc := Id.run do
  if !q.code.any (· matches .ret false) then return q
  let .ok live := q.reachable | return q
  if live.any (fun (ins,_) => ins matches .ret false) then return q
  return q.withCode (q.code.map fun ins => if ins matches .ret false then .fault else ins)

/-- Propose a select only at a comparison whose emitted label has an
assignment. Higher priority branch decisions keep their original PCs. -/
def candidate (p : Checked) (name symbol : String) (unit : C.TranslationUnit)
    (index := scalarWorkers unit) : Checked :=
  let p := {p with procs := p.procs.map total}
  if p.procs.any (fun q => q.code.any (fun ins => (offer q ins).isSome)) then
    let workers := symbols p name symbol unit index.get
    {p with procs := p.procs.map fun q =>
      (workers.find? (·.1 == q.decl.name)).elim q fun (_,sites) => (assignments q sites).getD q}
  else p

end Vive.Compiler.Rendered.Literals
