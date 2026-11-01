-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Scope
import Vive.SourceFiles
import Vive.LowLevel
import Vive.Values.Check

namespace Vive.Compiler

/-- The frame convention determines which evidence accompanies a checked graph. -/
inductive Admission where
  | partitioned (program : LowLevel.Checked)
  | localSlots (program : Values.Checked)

private def Scope.check (scope : Scope) : Frontend.Result Admission := do
  match scope.frame with
  | .partitioned => return .partitioned (← LowLevel.compileDocument (← Frontend.linkModules scope.modules))
  | .localSlots => return .localSlots (← Values.check (← Values.parseModulesForCheck scope.modules))

private def Admission.symbols : Admission → List (String × String × Bool)
  | .partitioned p => p.symbols.toList.map fun s => (s.origin, s.name, s.isPrivate)
  | .localSlots p => p.procs.map fun s => (s.decl.origin, s.decl.name, s.decl.isPrivate)

structure Symbol (size : Nat) where
  sectionId : Fin size
  isPrivate : Bool

structure Program where
  size : Nat
  sections : Vector Admission size
  entries : Std.HashMap String (Symbol size)
  procedureCount : Nat

def check (modules : List Source.Module) : Frontend.Result Program := do
  let scopes := (← scopes modules).toArray
  let sections ← scopes.toVector.mapM Scope.check
  let mut entries : Std.HashMap String (Symbol scopes.size) := {}
  let mut count := 0
  for index in List.finRange scopes.size do
    let scope := scopes[index]
    for (origin, name, isPrivate) in sections[index].symbols do
      if scope.instances.contains (origin, name) then continue
      count := count + 1
      if let some prior := entries[name]? then
        if isPrivate then continue
        if !prior.isPrivate then throw s!"duplicate procedure '{name}'"
      entries := entries.insert name ⟨index, isPrivate⟩
  return ⟨scopes.size, sections, entries, count⟩

def load (file : System.FilePath) : IO Program := do
  let sources ← Source.load file
  IO.ofExcept (sources.modules >>= check)

def Program.lookup (p : Program) (name : String) : Frontend.Result (Fin p.size) :=
  match p.entries[name]? with
  | some symbol => pure symbol.sectionId
  | none => .error (if name == "main" then "expected a main procedure" else s!"unknown procedure '{name}'")

def Program.entry (p : Program) (name : String) : Frontend.Result Admission := do
  return p.sections[← p.lookup name]

def Program.description (p : Program) :=
  match p.sections.toList with
  | [.localSlots _] => s!"checked {p.procedureCount} typed procedures"
  | _ => s!"checked {p.procedureCount} procedures"

end Vive.Compiler
