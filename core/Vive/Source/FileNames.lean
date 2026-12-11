-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Paths
import Vive.Source.Procedure
import Vive.Source.Comments
import Vive.Source.Targets
import Vive.Surface.Frame.CallScope

namespace Vive.Source

structure FileImport where
  name : String
  alias : Option String
  line : Nat
  public_ : Bool := false

/-- A path is distinct from a protocol or a dotted module name. -/
def FileImport.isPath (name : String) := name.endsWith ".vive" || name.contains '/'

def FileImport.parse? (line : Nat) : List String → Option FileImport
  | ["import",name,"as",alias] => some ⟨name,some alias,line,false⟩
  | ["import",name] => if FileImport.isPath name then some ⟨name,none,line,false⟩ else none
  | _ => none

/-- Expand a group to the same paths as individual file imports. -/
def FileImport.group? (line : Nat) (public_ : Bool) (names : List String) : Option (Array FileImport) :=
  if !names.isEmpty && names.all (fun n => Identifier.valid n true || FileImport.isPath n) then
    some (names.toArray.map fun n =>
      let path := if n.endsWith ".vive" then n else n ++ ".vive"
      ⟨path,none,line,public_⟩)
  else none

/-- Discovery and declaration lowering agree on the files in a source row.
    Each dependency keeps its defining path when the caller re-exports it. -/
def fileGroup? (r : Rows.Row) : Option (Array FileImport) :=
  match lineTokens r.slice with
  | "imports" :: names => FileImport.group? r.number false names
  | "pub" :: "imports" :: names => FileImport.group? r.number true names
  | ["pub","import",name] => (FileImport.parse? r.number ["import",name]).map fun dep =>
    #[{dep with public_ := true}]
  | _ => none

def FileImport.fromRow (hidden : Std.HashSet Nat) (r : Rows.Row) : Option FileImport :=
  if (r.slice.trimLeft.dropPrefix? "import".toSubstring).isSome && !hidden.contains r.number then
    FileImport.parse? r.number (lineTokens r.slice)
  else none

def FileImport.batch? (hidden : Std.HashSet Nat) (r : Rows.Row) : Option (Array FileImport) :=
  let group := if fileGroupDirective r.slice && !hidden.contains r.number then fileGroup? r else none
  group <|> (FileImport.fromRow hidden r).map (fun dep => #[dep])

/-- An unindented member of a code family may itself be named `imports`. -/
def FileImport.scan (source : String) (hidden : Std.HashSet Nat) (c : Rows.Cursor)
    (codes : Bool) (out : Array FileImport) : Array FileImport :=
  if _h : c.byte < source.utf8ByteSize then
    let row := c.row source
    let next := codeRegion codes row.slice (hidden.contains row.number)
    let deps := if codes then out else match FileImport.batch? hidden row with
      | none => out
      | some ds => out ++ ds
    FileImport.scan source hidden row.after next deps
  else out
termination_by source.utf8ByteSize - c.byte
decreasing_by
  have := Rows.lineEnd_ge source c.byte
  simp only [row,Rows.Cursor.row,Rows.Row.after]
  omega

/-- Import order is preserved in snapshots, including through file aliases. -/
def fileImports (source : String) (unit : Option Module) : Array FileImport :=
  match unit with
  | some m => m.declarations.filterMap fun d => FileImport.parse? d.header.number d.words
  | none => FileImport.scan source (Comments.hidden source) {} false #[]

/-- Capture prepends resolved paths. Pair each authored import with the
    file the loader chose, preserving repeated imports and their order. -/
def importBindings (rows : Array α) (edges : List String) : Array (α × String) :=
  rows.zip edges.reverse.toArray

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
  {names with procedures := add other.procedures names.procedures, types := add other.types.bindings names.types.bindings}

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
