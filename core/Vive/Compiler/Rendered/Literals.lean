-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Fusion
import Vive.Core.Native.ScalarC.Group
import Vive.Core.Native.ViewC.Group.Discovery
import Vive.Core.Native.ObjectC.Group.Routing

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

private def viewWrites (w : C.Views.Worker) : Std.HashSet String :=
  .ofList <| w.blocks.filterMap fun (l,b) =>
    match b with
    | .assign .. => some (C.Views.Control.name l)
    | _ => none

/-- Delay parsing until literal or decision recovery needs the definitions. -/
def scalarWorkers (unit : C.TranslationUnit) : Thunk (Worker.Index unit.definitions) :=
  .mk fun _ => DefinitionIndex.prepare Parser.parseWorker unit.definitions

def viewWorkers (unit : C.TranslationUnit) : Thunk (C.Views.Program.Index unit.definitions) :=
  .mk fun _ => C.Views.Program.index unit.definitions

def objectWorkers (unit : C.TranslationUnit) : Thunk (C.Objects.Machine.Index unit) :=
  .mk fun _ => C.Objects.Machine.Index.prepare unit

/-- Every index stores the complete parse, including its declaration order. -/
theorem sameIndex {read : String → Option α} (a b : Thunk (DefinitionIndex read texts)) : a = b := by
  rcases a with ⟨left⟩
  rcases b with ⟨right⟩
  apply congrArg Thunk.mk
  funext x
  rcases left x with ⟨_,rfl⟩
  rcases right x with ⟨_,rfl⟩
  rfl

/-- A scalar worker signature needs storage for every argument.
    Delay reading the whole unit when no such signature can match. -/
def scalarGroup (p : Checked) (name symbol : String) (unit : C.TranslationUnit)
    (index : Thunk (Worker.Index unit.definitions)) : Option (List (Group.Member p unit.definitions)) := do
  let proc ← p.findProc? name
  guard (proc.decl.args.all fun arg => (Workers.storage arg.ty).isSome)
  (Group.gather p unit.definitions name symbol index.get).toOption

private def proposes (q : CheckedProc) := q.code.any fun ins => (offer q ins).isSome

private def symbols (p : Checked) (name symbol : String) (unit : C.TranslationUnit)
    (index : Thunk (Worker.Index unit.definitions)) (views : Thunk (C.Views.Program.Index unit.definitions))
    (objects : Thunk (C.Objects.Machine.Index unit)) : List (String × (Nat → Bool)) := Id.run do
  if let some members := scalarGroup p name symbol unit index then
    return members.map fun x => (x.key.1,written x.worker)
  let some q := p.findProc? name | return []
  if q.decl.args.all (fun a => (Native.ViewC.object a.ty).isSome) then
    let skip := fun callee => (p.findProc? callee).any (·.decl.nativeLeaf.isSome)
    if let .ok members := Native.ViewC.Group.members p unit.definitions (name,symbol) skip views.get then
      return members.map fun x =>
        let labels := deferredIndex fun _ => viewWrites x.worker
        (x.key.1,fun pc => labels.get.contains (C.label pc))
  if let .ok members := Native.ObjectC.Group.members p unit (name,symbol) objects.get then
    return members.map fun x =>
      (x.key.1,fun pc => (x.worker.fetch (C.label pc)).any (· matches .assign ..))
  if !proposes q then return []
  return (index.get.get (·.name) symbol).toList.map fun w => (name,written w)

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
    (index := scalarWorkers unit) (views := viewWorkers unit) (objects := objectWorkers unit) : Checked :=
  let p := {p with procs := p.procs.map total}
  if p.procs.any proposes then
    let workers := Analysis.Associations.ofList (symbols p name symbol unit index views objects)
    {p with procs := p.procs.map fun q =>
      ((workers.lookup q.decl.name).bind (assignments q)).getD q}
  else p

end Vive.Compiler.Rendered.Literals
