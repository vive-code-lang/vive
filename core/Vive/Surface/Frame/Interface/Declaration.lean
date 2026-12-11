-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import Vive.Surface.Frame.Data
import Vive.Source.Procedure
import Vive.Source.HeaderKinds

/-! Readers for interface members, implementations and dynamic bindings. -/
namespace Vive.Surface.Frame.Interface
open Data (declarationLine)
open Parser (takePrefix commaList manyWhile)

def applied (name : String) (args : List String) :=
  if args.isEmpty then name else name ++ "<" ++ String.intercalate "," args ++ ">"

def memberHeader (scope : HeaderScope) (file : Option String) (shared : Array Token) : Parse Source.Declaration := do
  let first := (← Surface.peek).toSite.token "fn"
  discard <| Surface.accept "fn"
  let tail ← takePrefix (fun t _ => ![";","}","<eof>"].contains t.text)
  let tokens := #[first] ++ tail.push ((← Surface.peek).toSite.token "<eof>")
  let h ← liftM <| Logical.parseTokens (← get).path file tokens scope.signatures scope.defaults (shared:=shared)
  let name := h.declaration.procedure.get!.name
  unless Identifier.valid name && h.expression.isEmpty && !Logical.hasBodyMarker tokens do
    Surface.syntaxError first "expected an interface method signature"
  unless h.inputs.head?.any (fun x => ["Self","ref<Self>"].contains x.ty) do
    Surface.syntaxError first "the first method input must be Self or ref<Self>"
  return h.declaration

def delimiter (commas : Bool) : Parse Unit := do
  if (← Surface.peek).text == "}" then return ()
  if commas then
    if ← Surface.accept "," then return ()
  Surface.expect ";"

/-- A final delimiter may be omitted. Dynamic cases also admit commas. -/
@[specialize] def braced (item : Parse α) (commas := false) : Parse (Array α) := do
  Surface.expect "{"
  let rows ← manyWhile (·.text != "}") (item <* delimiter commas)
  Surface.expect "}"
  return rows

abbrev Member := Sum String Source.Declaration

def member (scope : HeaderScope) (file : Option String) (shared : Array Token) : Parse Member := do
  if ← Surface.accept "type" then return .inl (← Surface.identifier).text
  return .inr (← memberHeader scope file shared)

def associated (rows : List Member) := "Self" :: rows.filterMap (fun | .inl x => some x | .inr _ => none)
def methods (rows : List Member) := rows.filterMap (fun | .inr x => some x | .inl _ => none)

def method (vis : List String) (name : String) (types members : List String) (inlineOpen : Bool) (d : Source.Declaration) : Source.Declaration :=
  let p := d.procedure.get!
  let procName := applied (name ++ "_" ++ p.name) types
  let openReceiver? := if inlineOpen then p.frame.entry.findSome? (fun
    | .slot f => some f.name | _ => none) else none
  let frame := {p.frame with openReceiver?, member := some ⟨name,p.name,members⟩}
  let words := vis ++ ["method",procName] ++ d.header.words.drop 2
  {header := {d.header with content := .text words}, procedure := some {p with name := procName,frame}}

/-- Bind a common prefix once as an ordinary input-only signature. -/
def common (scope : HeaderScope) (name : Token) : Parse (Array Token) := do
  if (← Surface.peek).text == "{" then return #[]
  let args ← takePrefix (fun t _ => !["{",";","}","<eof>"].contains t.text)
  let tokens := #[name.toSite.token "signature",name] ++ args.push ((← Surface.peek).toSite.token "<eof>")
  let (_,sig) ← liftM <| Logical.signatureTokens (← get).path tokens scope.defaults scope.signatures
  unless Logical.InputGroup.eligible sig do
    Surface.syntaxError name "expected a nonempty signature with inputs only"
  return (Logical.InputGroup.contents sig).toArray

def protocol (scope : HeaderScope) (file : Option String) (vis : List String) : Parse (Array Source.Declaration) := do
  let name ← Surface.identifier
  let shared ← common scope name
  let rows := (← braced (member scope file shared)).toList
  let types := associated rows
  let declarations := methods rows
  let members := declarations.map (·.procedure.get!.name)
  unless !members.isEmpty && Vive.allDistinct (types ++ members) do
    Surface.syntaxError name "an interface needs distinct members and at least one method"
  return (declarations.map (method vis name.text types members scope.defaults.inlineOpen)).toArray

def parameters : Parse (List String) := do
  unless ← Surface.accept "<" do return []
  let names ← commaList Surface.identifier
  Surface.expect ">"
  return names.toList.map (·.text)

def assignment (file : Option String) : Parse Source.Line := do
  let type ← Surface.accept "type"
  let name ← Surface.identifier
  Surface.expect "="
  let target ← parseWord [";","}"]
  return declarationLine file name [if type then "type" else "method",name.text,target]

def implementation (file : Option String) : Parse Source.Declaration := do
  let params ← parameters
  let name ← Surface.reference
  Surface.expect "for"
  let receiver ← parseWord ["{"]
  let body ← braced (assignment file)
  return {header := declarationLine file name (["impl",name.text,receiver] ++ params),body}

def alternative (file : Option String) : Parse Source.Line := do
  let tag ← Surface.identifier
  Surface.expect ":"
  let ty ← parseWord [",",";","}"]
  return declarationLine file tag [tag.text,ty]

def alternatives (file : Option String) : Parse (Array Source.Line) := do
  if ← Surface.accept ";" then return #[]
  braced (alternative file) true

def dynamicDeclarations (file : Option String) (vis : List String) (name : Token) (contract : String)
    (cases : Array Source.Line) : Array Source.Declaration :=
  if cases.isEmpty then #[{header := declarationLine file name (vis ++ ["record",name.text,"dynamic",contract])}]
  else
    let fields := cases.toList.map fun c => [c.words[0]!,"value:" ++ c.words[1]!]
    #[{header := declarationLine file name (vis ++ ["variant",name.text,"="] ++ List.intercalate ["|"] fields)},
      {header := declarationLine file name ["dynamic",contract,name.text],body := cases}]

def namedDynamic (file : Option String) (vis : List String) : Parse (Array Source.Declaration) := do
  let name ← Surface.identifier
  Surface.expect "="
  let contract ← parseWord ["{",";"]
  return dynamicDeclarations file vis name contract (← alternatives file)

def dynamic (scope : HeaderScope) (file : Option String) (vis : List String) : Parse (Array Source.Declaration) := do
  if (← Surface.peekAt 1).text == "=" then return ← namedDynamic file vis
  let name ← Surface.peek
  let defaults := {scope.defaults with inlineOpen := true}
  let methods ← protocol {scope with defaults} file vis
  return methods ++ dynamicDeclarations file vis name name.text #[]

def parse (file : Option String) (isPrivate : Bool) (scope : HeaderScope := {}) : Parse (Array Source.Declaration) := do
  let t ← Surface.take
  let vis := if isPrivate then ["private"] else []
  match t.text with
  | "interface" => protocol scope file vis
  | "impl" => return #[← implementation file]
  | "dynamic" => dynamic scope file vis
  | _ => Surface.syntaxError t "expected an interface declaration"

end Vive.Surface.Frame.Interface
