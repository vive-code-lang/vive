-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Procedure
import Vive.Source.Comments
import Vive.Source.Targets
import Vive.Surface.Frame.CallScope

namespace Vive.Source

/-- An emitted Core import resolves from the output directory, including for CLI
    typed units and ordinary procedure exports. -/
def relativeImport (path dir : System.FilePath) : String := Id.run do
  let mut origin := dir.components
  let mut target := path.components
  while !origin.isEmpty && !target.isEmpty && origin.head! == target.head! do
    origin := origin.tail!
    target := target.tail!
  return (System.mkFilePath (List.replicate origin.length ".." ++ target)).toString

structure FileImport where
  name : String
  alias : Option String
  line : Nat

def FileImport.parse? (line : Nat) : List String → Option FileImport
  | ["import",name,"as",alias] => some ⟨name,some alias,line⟩
  | ["import",name] => if name.endsWith ".vive" || name.contains '/' then some ⟨name,none,line⟩ else none
  | _ => none

def FileImport.fromRow (hidden : Std.HashSet Nat) (r : Rows.Row) : Option FileImport :=
  if (r.slice.trimLeft.dropPrefix? "import".toSubstring).isSome && !hidden.contains r.number then
    FileImport.parse? r.number (lineTokens r.slice)
  else none

/-- Import order is preserved in snapshots, including through file aliases. -/
def fileImports (source : String) (unit : Option Module) : Array FileImport :=
  match unit with
  | some m => m.declarations.filterMap fun d => FileImport.parse? d.header.number d.words
  | none => Rows.collectWith source (FileImport.fromRow (Comments.hidden source)) {} #[]

/-- Files have lexical names even outside a package. A named import presents
    only its public procedure contracts. Type identity is independent of the
    caller's choice of qualifier. -/
structure FileNames where
  imports : Std.HashMap String String := {}
  procedures : Std.HashMap String String := {}
  types : Surface.Frame.TypeNames := {}
  deriving Inhabited

namespace FileNames

def modulePrefix (mod : String) := "module_" ++ Identifier.component mod ++ "_"

def exports (unit : Module) (qualifier : String) : FileNames := Id.run do
  let mut names : FileNames := {}
  for d in unit.declarations do
    if let some name := Surface.Frame.TypeNames.declared? d then
      names := {names with types := names.types.insert name (qualifier ++ name)}
    if let some p := d.procedure then
      let n := Targets.name p.name
      if !d.isPrivate then names := {names with procedures := names.procedures.insert n (qualifier ++ n)}
  return names

def includeAs (names other : FileNames) (alias : String) : FileNames :=
  let add := fun (source dest : Std.HashMap String String) =>
    source.fold (fun env n symbol => env.insert (alias ++ n) symbol) dest
  {names with procedures := add other.procedures names.procedures, types := add other.types names.types}

def symbol (names : FileNames) (n : String) := names.procedures.getD n n

def calls (names : FileNames) (s : Surface.Frame.Callables) : Surface.Frame.Callables :=
  names.procedures.fold (fun (calls : Surface.Frame.Callables) n sym =>
    match s.shared[sym]? with
    | none => calls
    | some c => {calls with shared := calls.shared.insert n c, members := calls.members.add n c})
    {s with nominals := names.types}

def link (names : FileNames) (unit : Module) : Module := Id.run do
  let rename := fun (l : Line) =>
    {l with content := Id.run (Targets.mapInstruction l.content (pure ∘ names.symbol))}
  let declarations := unit.declarations.map fun d => Id.run do
    if let ["import",_,"as",alias] := d.words then
      return {d with header := {d.header with content := ["import",names.imports[alias]!]}}
    let body := d.body.map rename
    if let some p := d.procedure then
      let n := Targets.name p.name
      let target := names.symbol n
      if n == target || d.isPrivate then return {d with body}
      return {d.renameProcedure (target ++ p.name.drop n.length) with body, sourceName? := some (d.sourceName?.getD n)}
    return {d with header := rename d.header,body}
  return {unit with declarations}

end FileNames

end Vive.Source
