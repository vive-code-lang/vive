-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Headers.Rows
import Vive.Surface.Frame.Family.Collection
import Vive.Surface.Frame.Family.Render
import Vive.Surface.Frame.Family.Lookup.Single

/-! Prepare a spelling lookup, choosing between literal comparisons
    and the indexed standard family. The vocabulary retains its own
    header and member rows. -/
namespace Vive.Surface.Frame.CodeLookup

structure Request where
  plain : List String
  operation : String
  field : Option String

def request (path : String) (number : Nat) (header : List String) : Except String Request := do
  let req ← match header.reverse with
    | col :: "by" :: op :: "lookup" :: rest => pure (Request.mk rest.reverse op (some col))
    | op :: "lookup" :: rest => pure (Request.mk rest.reverse op none)
    | _ => failAt path (Site.atPosition number 1) "S_SYNTAX" "expected lookup NAME [by COLUMN]"
  unless Identifier.valid req.operation do
    failAt path (Site.atPosition number 1) "S_SYNTAX" "invalid lookup procedure name"
  return req

def members (path : String) (lines : Array String) (pos : Nat) (rows : Array Source.Line := #[]) (depth := 0) :
    Array Source.Line :=
  if live : pos < lines.size then
    let line := lines[pos]
    let words := Source.tokens line
    if depth == 0 && Source.Rows.topLevel line.toSubstring then rows
    else
      let acc := if words.isEmpty then rows else rows.push ⟨pos+1,.text words,some path,1⟩
      members path lines (pos+1) acc (Source.Headers.memberDepth depth words)
  else rows
termination_by lines.size-pos

def vocabulary (path : String) (lines : Array String) (pos : Nat) (words : List String) : Array Source.Line :=
  let form := Source.catalog words
  let rows := if form.isInline then #[] else members path lines (pos+1)
  (Source.Headers.catalogDeclaration form ⟨pos+1,.text words,some path,1⟩ rows).body

def capture (path : String) (lines : Array String) (pos : Nat) (words : List String) : Source.Declaration :=
  {exported:=Source.RowHead.begins lines[pos]!.toSubstring ["pub"],header:=⟨pos+1,.text words,some path,1⟩,
   body:=CodeColumns.complete (CodeColumns.annotate (vocabulary path lines pos words))}

abbrev Key := Array UInt8 × Nat

def column (d : Source.Declaration) (field : String) : Except String Nat := do
  let columns ← CodeColumns.columns d id
  let some index := CodeColumns.byteIndex? columns (d.header.words[1]! ++ "." ++ Source.memberName field)
    | invalidCodeRow d.header s!"lookup requires a bytes column named '{field}'"
  return index

structure Builder where
  seen : Std.HashSet (Array UInt8)
  keys : Array Key

def Builder.start (n : Nat) : Builder := ⟨.emptyWithCapacity n,.emptyWithCapacity n⟩

def Builder.add (codes : CodeGroup) (field : String) (index : Nat) (b : Builder) (row : Source.Line) :
    Except String Builder := do
  let some raw := row.words[index+1]? | invalidCodeRow row s!"missing lookup key '{field}'"
  let key ← (CodeColumns.readBytes raw).tryCatch (invalidCodeRow row)
  if key.isEmpty then invalidCodeRow row s!"empty lookup key in '{field}'"
  let {seen,keys} := b
  let (found,seen) := seen.containsThenInsert key
  if found then invalidCodeRow row s!"duplicate lookup key in '{field}'"
  return ⟨seen,keys.push (key,codes.members[keys.size]!.2)⟩

def keys (d : Source.Declaration) (field : Option String) : Except String (Array Key) := do
  let codes ← CodeGroup.read (CodeColumns.vocabulary d)
  let some name := field | return codes.members.map fun (k,n) => (k.toUTF8.data,n)
  let index ← column d name
  return (← d.body.foldlM (Builder.add codes name index) (.start codes.members.size) (start:=1)).keys

inductive Strategy where
  | literals
  | indexed
  | single (image : Single.Image)

def strategy (labels : Array Key) : Strategy :=
  if Literals.prefer labels then .literals
  else match Single.generate? labels with
    | some t => .single t
    | none => .indexed

def Strategy.family : Strategy → String
  | .single _ => "CodeLookupSingle"
  | .indexed | .literals => "CodeLookup"

def searchBody (family : DeclarationFamily) (args : List String) :=
  let env := Std.HashMap.ofList (family.names.toList.zip args)
  (Array.range family.body.size).map fun j => (family.row j env).text

def standard (operation group : String) (labels : Array Key) : Except String (Array String) :=
  render (templates source)
where
  -- Share the parsed templates while leaving them unevaluated in programs without lookups.
  @[noinline] templates (src : String) : Thunk (Except String DeclarationFamilies) :=
    Thunk.mk fun _ => declarationFamilies "std/code_lookup.vive" src
  render (library : Thunk (Except String DeclarationFamilies)) : Except String (Array String) := do
    let families ← library.get
    let plan := strategy labels
    let some family := families[plan.family]? | throw s!"missing standard {plan.family} family"
    match plan with
    | .literals => return Literals.rows operation labels
    | .indexed =>
      let (packed,longest,mask) := tables group labels
      return packed ++ searchBody family [operation,group,toString longest,toString mask]
    | .single t => return t.render group ++ searchBody family (operation::group::t.shape.parameters)

def publish (exported : Bool) (line : String) :=
  if exported && (line.startsWith "fn " || line.startsWith "codes ") then "pub " ++ line else line

def expand (path : String) (lines : Array String) (pos : Nat) : Except String (Array String) := do
  let header := Codes.namedMacro (Source.catalogTokens lines[pos]!.toSubstring)
  let parts := Source.codeParts header
  let req ← request path (pos+1) parts.1
  let doc := capture path lines pos header
  let labels ← keys doc req.field
  let family := Source.memberName header[1]!
  let group := "_codes_" ++ (if family.contains '-' then Identifier.component family else family)
  let body ← standard req.operation group labels
  return (body.push (String.intercalate " " (req.plain ++ parts.2))).map (publish doc.exported)

end Vive.Surface.Frame.CodeLookup
