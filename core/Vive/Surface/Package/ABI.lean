-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.TypeAnnotation
import Vive.Surface.Package.ABI.Split

namespace Vive.Surface.Package
open Vive.Compiler.Package (CallContract)

structure ABI where
  layout : ProcedureLayout
  contract : CallContract
  producer : Option Provider.CallPlan

private def exitName (names : Array String) := Source.Exit.mk false names.toList

def Plan.results (env : TypeEnv) (ty : FunctionType) (f : Member) (symbol site : String)
    (args : Arguments) : Result ResultSlots :=
  match env.residentProducers[symbol]? with
  | some role => acquire env args ty symbol site role
  | none => if f.exits.isEmpty then .ok (single env ty.result args.slots)
            else split env ty.result site f.exits args.slots

def Plan.assemble (f : Member) (symbol site : String) (args : Arguments) (out : ResultSlots) : ABI :=
  let logical : Source.LogicalCall := ⟨none,args.edits.toList,args.consumed.toList,out.yes.toList,out.no.toList,none⟩
  let frame : Source.Signature := {
    entry := out.slots.formals.toList.map .slot
    ok := exitName (args.live ++ out.yes)
    err := exitName (args.live ++ out.no)
    logical := some logical}
  let layout := {name := symbol,frame,inputs := args.groups,outputs := out.outputs,ownerViews := args.ownerViews,
                 isPrivate := false,checkedInputs := true,exits := if f.exits.isEmpty then none else some out.projections : ProcedureLayout}
  ⟨layout,⟨symbol,site,(args.contracts ++ out.contracts).toList,!f.exits.isEmpty,f.effects.any (·.text == "spawn")⟩,out.producer⟩

/-- Lay out a member exactly once for both the Core implementation header and Surface
    call emission. Split exits can share a payload home only at the same nominal type. -/
def memberABI (env : TypeEnv) (m : Interface) (f : Member) : Result ABI := do
  let symbol := memberName m.package m.name f.name.text
  let ty := env.signatures[symbol]!
  let site := s!"{(m.procedureSite f.name.text).1}:{f.name.line}: {m.name}.{f.name.text}"
  let args := Plan.arguments env ty symbol
  return Plan.assemble f symbol site args (← Plan.results env ty f symbol site args)

/-- Keep the interface's slot order and ownership but let a Core body choose local names. -/
def implementationHeader (l : ProcedureLayout) (actuals : List String) (site : String) : Result (List String) := do
  let args := l.frame.formals
  unless args.length == actuals.length && Vive.allDistinct actuals do
    throw s!"{site}: expected {args.length} distinct implementation formals"
  let mut names : Std.HashMap String String := {}
  let mut words := #["proc",l.name,"in"]
  for (s,n) in args.zip actuals do
    if n.endsWith "?" == s.live then throw s!"{site}: output formals must be marked vacant (?)"
    let name := if s.live then n else n.dropRight 1
    names := names.insert s.name name
  for (s,n) in args.zip actuals do
    if s.byValue then words := words.push "val"
    words := words.push (n ++ ":" ++ Frame.reanchor (s.type.getD "word") (fun root => names.getD root root))
  let cols := fun (e : Source.Exit) => if e.fields.isEmpty then ["-"] else e.fields.map (fun n => names.get! n)
  return words.toList ++ ["ok"] ++ cols l.frame.ok ++ ["err"] ++ cols l.frame.err

end Vive.Surface.Package
