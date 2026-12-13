-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import Vive.Source.Comments
import Vive.Source.PathLiteral
import Vive.Source.Paths
import Vive.Source.Syntax
import Vive.Source.Visibility
import Vive.Std.Manifest
import Vive.Surface.Frame.Callable
import Vive.Surface.Frame.Logical.Rows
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
  kind : ImportKind := .plain
  selected : Array (String × String) := #[]
  relative : Bool := false
  deriving Inhabited

namespace FileImport

def public_ (d : FileImport) := d.kind == .publish

def protocol? (d : FileImport) : Option Vive.Std.Library :=
  if d.relative then none else Vive.Std.Library.all.find? (fun lib => d.name == "std." ++ lib.name)

def label (d : FileImport) :=
  if d.relative then d.name else d.name.replace "." "/" ++ ".vive"

open Surface hiding Cursor

private def selection : Parse (String × String) := do
  let key ← identifier
  let local_ ← if ← accept "as" then identifier else pure key
  if Frame.Callable.primitiveConversion local_.text then
    syntaxError local_ s!"'{local_.text}' names a primitive numeric conversion. Choose another import name."
  return (key.text,local_.text)

private def item (kind : ImportKind) : Parse FileImport := do
  let head ← peek
  let relative := head.text.startsWith "\""
  let name ← if relative then do
    discard take
    let .ok path := PathLiteral.quoted head.text | syntaxError head "expected a quoted file path"
    unless (System.FilePath.mk path).isRelative && path.endsWith ".vive" do
      syntaxError head "expected a relative .vive file path"
    pure path
  else referenceFields (← identifier).text
  let dep : FileImport := {name,alias := none,line := head.line,kind,relative}
  if dep.protocol?.isSome then
    if dep.public_ then syntaxError head "a protocol belongs to the importing file"
    return dep
  let alias ← if ← accept "as" then pure (← identifier).text
    else if relative then pure ((System.FilePath.mk name).fileStem.getD "")
    else pure (Identifier.short name)
  if let some reason := qualifierError? alias then syntaxError head reason
  let selected ← if ← accept "(" then do
    let members ← Parser.commaList selection
    expect ")"
    pure members
  else pure #[]
  if dep.public_ && selected.isEmpty then syntaxError head "list the names to re-export in parentheses"
  return {dep with alias := some alias,selected}

def declaration : Parse (Array FileImport) := do
  let public_ ← accept "pub"
  expect "import"
  let items ← Parser.commaList (item (if public_ then .publish else .plain))
  expect "<eof>"
  return items

/-- Stop at the first exposed line break outside parentheses. The lexer
    consumes complete comments and quoted paths, including embedded punctuation. -/
def rowTokens (path source : String) (pos line column depth : Nat) (out : Array Token) :
    Except String (Array Token × Rows.Cursor) :=
  let site := Site.atPosition line column
  let done := fun () => .ok (out.push (site.token "<eof>"),⟨pos+1,line⟩)
  if h : pos < source.utf8ByteSize then
    if depth == 0 && source.getUtf8Byte pos h == Lexer.ascii '\n' then done ()
    else Lexer.scanStep source path true pos line column h fun i l c spelling =>
      match spelling with
      | none => rowTokens path source i.val l c depth out
      | some word => rowTokens path source i.val l c (Frame.Logical.Rows.depthAfter word depth) (out.push (site.token word))
  else done ()
termination_by source.utf8ByteSize - pos
decreasing_by all_goals have := i.property; omega

def readRow (path : String) (row : Rows.Row) : Except String (Array FileImport × Rows.Extent) := do
  let (ts,stop) ← rowTokens path row.slice.str row.slice.startPos.byteIdx row.number 1 0 #[]
  let (imports,_) ← Pass.finish declaration {path,tokens := ts,logicalFrame := true}
  return (imports,row.after.extent stop)

def moduleRow (path : String) (row : Rows.Row) : Except String (String × Rows.Extent) := do
  let (ts,stop) ← rowTokens path row.slice.str row.slice.startPos.byteIdx row.number 1 0 #[]
  let read := do
    expect "module"
    let name ← referenceFields (← identifier).text
    expect "<eof>"
    return name
  let (name,_) ← Pass.finish read {path,tokens := ts,logicalFrame := true}
  return (name,row.after.extent stop)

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
  owner? : Option String := none
  items : Array FileImport := #[]
  deriving Inhabited

def ImportHeader.read (path source : String) : Except String ImportHeader := do
  let hidden := Comments.hidden source
  let step := fun (row : Rows.Row) (state : Rows.Section × ImportHeader) => do
    if hidden.contains row.number then return (state, {})
    let (next,decl) := state.1.advance row.slice
    let info := state.2
    unless decl do return ((next,info),{})
    if RowHead.begins row.slice ["module"] then
      let (owner,extent) ← FileImport.moduleRow path row
      if info.owner?.isSome then throw s!"{path}:{row.number}: duplicate module name"
      return ((next,{info with owner? := some owner}),extent)
    if fileGroupDirective row.slice then
      let (items,extent) ← FileImport.readRow path row
      let deps := items.filter (·.protocol?.isNone)
      return ((next,{info with items := info.items ++ deps}),extent)
    return ((next,info),{})
  return (← Rows.foldM source step {} (.declarations,{})).2

def fileImports (source : String) (unit : Option Module) : Array FileImport :=
  match unit with
  | some m => m.declarations.filterMap fun d => FileImport.parse? d.header.number d.words
  | none => ((ImportHeader.read "<source>" source).toOption.getD {}).items

/-- Preserve source order, including repeated imports of the same provider. -/
def importBindings (rows : Array α) (edges : List String) : Array (α × String) :=
  rows.zip edges.reverse.toArray

end Vive.Source
