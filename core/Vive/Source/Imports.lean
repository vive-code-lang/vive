-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import Vive.Source.LocalNames
import Vive.Source.Rows.Tokens
import Vive.Source.PathLiteral
import Vive.Source.Paths
import Vive.Source.Syntax
import Vive.Source.Visibility
import Vive.Std.Manifest
import Vive.Surface.Frame.Callable
import Vive.Surface.Syntax.Lists

/-! Each import binds a lexical qualifier and an optional list of exact
    names. Discovery and declaration lowering consume the same rows. -/
namespace Vive.Source

inductive ImportKind where
  | plain | publish | provider
  deriving BEq, DecidableEq, Inhabited

structure FileImport where
  name : String
  alias : Option String
  line : Nat
  column : Nat := 1
  kind : ImportKind := .plain
  selected : Array (String × String) := #[]
  relative : Bool := false
  deriving Inhabited

namespace FileImport

def public_ (d : FileImport) := d.kind == .publish

def standard (dep : FileImport) := !dep.relative && dep.name.startsWith "std."

def protocol? (d : FileImport) : Option Vive.Std.Library :=
  if d.relative then none else Vive.Std.Library.all.find? (fun lib => d.name == "std." ++ lib.name)

def label (d : FileImport) :=
  if d.relative then d.name else d.name.replace "." "/" ++ ".vive"

open Surface hiding Cursor

def selection : Parse (String × String) := do
  let member := Parser.memberName "an import member"
  let key ← member
  let local_ ← if ← accept "as" then member else pure key
  if Core.primitiveConversion local_.text then
    syntaxError local_ s!"'{local_.text}' names a primitive numeric conversion. Choose another import name."
  return (key.text,local_.text)

def filePath : Parse String := do
  let head ← take
  let .ok path := PathLiteral.quoted head.text | syntaxError head "expected a quoted file path"
  unless (System.FilePath.mk path).isRelative && path.endsWith ".vive" do
    syntaxError head "expected a relative .vive file path"
  return path

def moduleName : Parse String := do
  let part : Parse Token := do return (← identifier).unquoted
  dottedFields part (← part).text

def defaultAlias (d : FileImport) :=
  if d.relative then (System.FilePath.mk d.name).fileStem.getD "" else Identifier.short d.name

def qualifier (head : Token) (dep : FileImport) : Parse String := do
  if ← accept "as" then return (← Parser.memberName "an import qualifier").text
  let alias := dep.defaultAlias
  match qualifierError? alias with
  | some reason => syntaxError head reason
  | none => pure alias

def members : Parse (Array (String × String)) := do
  unless ← accept "(" do return #[]
  let names ← Parser.commaList selection
  expect ")"
  return names

def binding (head : Token) (dep : FileImport) : Parse FileImport := do
  if dep.protocol?.isSome then
    if dep.public_ then syntaxError head "a protocol belongs to the importing file" else pure dep
  else
    let alias ← qualifier head dep
    let selected ← members
    if dep.public_ && selected.isEmpty then syntaxError head "list the names to re-export in parentheses"
    else pure {dep with alias := some alias,selected}

def item (kind : ImportKind) : Parse FileImport := do
  let head ← peek
  let relative := head.text.startsWith "\""
  let name ← if relative then filePath else moduleName
  let dep : FileImport := {name,alias := none,line := head.line,column := head.column,kind,relative}
  binding head dep

def declaration : Parse (Array FileImport) := do
  let public_ ← accept "pub"
  expect "import"
  let items ← Parser.commaList (item (if public_ then .publish else .plain))
  expect "<eof>"
  return items

@[inline] def parseRow (read : Parse α) (path : String) (row : Rows.Row) : Except String (α × Rows.Extent) := do
  let (ts,stop) ← Rows.tokens path row
  let (value,_) ← Pass.finish read {path,tokens := ts}
  return (value,row.after.extent stop)

def moduleDeclaration : Parse String := do
  expect "module"
  let name ← moduleName
  expect "<eof>"
  return name

def readRow := parseRow declaration
def moduleRow := parseRow moduleDeclaration

/-- Core carries the file edge separately from the lexical scope. Protocol
    instructions still select the same checked library contract. -/
def words (d : FileImport) : List String :=
  match d.protocol? with
  | some lib => ["import",lib.name]
  | none => ["import",d.label,"as",d.alias.get!]

/-- Pre-lowered declarations already carry a physical label. -/
def parse? (line : Nat) : List String → Option FileImport
  | ["import",name,"as",alias] => some {name,alias := some alias,line,relative := FileImport.isPath name}
  | ["import",name] => if FileImport.isPath name then some {name,alias := none,line,relative := true} else none
  | _ => none

end FileImport

structure ImportHeader where
  module? : Option (String × Nat) := none
  items : Array FileImport := #[]
  locals : LocalNames.Inventory := {}

instance : Inhabited ImportHeader := ⟨{}⟩

@[inline] def ImportHeader.owner? (h : ImportHeader) := h.module?.map Prod.fst

def ImportHeader.step (path : String) (row : Rows.HeaderRow)
    (state : Rows.Section × ImportHeader) : Except String ((Rows.Section × ImportHeader) × Rows.Extent) := do
  let (next,decl) := state.1.advance row.slice
  let info := state.2
  unless decl do return ((next,info),{})
  if RowHead.begins row.slice ["module"] then
    let (owner,extent) ← FileImport.moduleRow path row.toRow
    if info.owner?.isSome then throw s!"{path}:{row.number}: duplicate module name"
    return ((.declarations,{info with module? := some (owner,row.number)}),extent)
  if fileGroupDirective row.slice then
    let (items,extent) ← FileImport.readRow path row.toRow
    let deps := items.filter (·.protocol?.isNone)
    return ((.declarations,{info with items := info.items ++ deps}),extent)
  return ((next,{info with locals := info.locals.add row}),{})

/-- The capture has already rendered source comments. -/
def ImportHeader.read (path source : String) : Except String ImportHeader := do
  return (← Rows.visit source (ImportHeader.step path) 0 0 (.declarations,{})).2

def fileImports (source : String) : Array FileImport :=
  ((ImportHeader.read "<source>" source).toOption.getD {}).items

/-- Preserve source order, including repeated imports of the same provider. -/
def importBindings (rows : Array α) (edges : List String) : Array (α × String) :=
  rows.zip edges.reverse.toArray

end Vive.Source
