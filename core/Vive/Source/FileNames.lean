-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Exports
import Vive.Source.Procedure
import Vive.Surface.Frame.CallScope.Index

namespace Vive.Source

/-- Published, selected and file-local names refer to declarations by
    identity. A local qualifier has no effect on the provider's symbols. -/
structure FileNames extends FileExports where
  imports : Symbols := {}
  types : Surface.Frame.TypeNames := {}
  own : FileExports := {}
  published : FileExports := {}
  deriving Inhabited

namespace FileNames

def modulePrefix (mod : String) := "module_" ++ Identifier.component mod ++ "_"

def declarationSymbol (names : FileNames) (n : String) := names.own.procedures.getD n n

def symbol (names : FileNames) (n : String) := names.procedures.getD n n

def calls (names : FileNames) (s : Surface.Frame.Callables) : Surface.Frame.Callables :=
  names.procedures.fold (fun calls n sym =>
    match s.shared[sym]? with
    | none => calls
    | some c => {calls with shared := calls.shared.insert n c, members := calls.members.add n c})
    {s with nominals := names.types}

def interfaces (names : FileNames) (s : Surface.Frame.Callables) := (names.calls s).firstMember?

/-- Rewrite only call operands, callback targets and the declaration
    itself. A place or a field can use the same spelling independently. -/
def link (names : FileNames) (unit : Module) : Except String Module := do
  let rename := fun (l : Line) =>
    {l with content := Id.run (Targets.mapInstruction l.content (pure ∘ names.symbol))}
  let declarations ← unit.declarations.mapM fun d => do
    if let ["import",label,"as",alias] := d.words then
      return {d with header := {d.header with content := ["import",names.imports.getD alias label]}}
    let d ← d.mapCallback (pure ∘ names.symbol)
    let body := d.body.map rename
    if let some p ← d.procedure? then
      let n := Targets.name p.name
      let target := names.declarationSymbol n
      if n == target then return {d with body}
      return {d.renameProcedure (target ++ p.name.drop n.length) with body, sourceName? := some (d.sourceName?.getD n)}
    return {d with header := rename d.header,body}
  return {unit with declarations}

end FileNames
end Vive.Source
