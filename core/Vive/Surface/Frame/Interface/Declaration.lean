-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Logical
import Vive.Source.Procedure
import Vive.Source.HeaderKinds

/-! Readers for interface members, implementations and dynamic bindings. -/
namespace Vive.Surface.Frame.Interface
open Parser (takePrefix commaList manyWhile)

def applied (name : String) (args : List String) :=
  if args.isEmpty then name else name ++ "<" ++ String.intercalate "," args ++ ">"

def memberName (h : Logical.Header) (types : List String) (tokens : Array Token) :=
  let name := h.declaration.procedure.get!.name
  if !h.binders.isEmpty && !tokens[2]?.any (·.text == "<") && h.suppliedBy ⟨"",types,[]⟩ then
    Source.Targets.name name else name

def memberHeader (scope : HeaderScope) (file : Option String) (shared : Array Token) (types : List String) :
    Parse Source.Declaration := do
  let first ← Surface.peek
  Surface.expect "fn"
  let tail ← takePrefix (fun t _ => !["<line>","<eof>"].contains t.text)
  let tokens := #[first] ++ tail.push ((← Surface.peek).toSite.token "<eof>")
  let s ← get
  let typeName? := s.typeName?.map (TypeLookup.shadow (parameterSites s.tokens types))
  let h ← liftM <| Logical.parseTokens s.path file tokens scope.signatures {scope.defaults with parameters := types} "" shared typeName?
  let name := memberName h types tokens
  unless Identifier.valid name true && h.expression.isEmpty && !Logical.hasBodyMarker tokens do
    Surface.syntaxError first "expected an interface method signature. Declare type parameters on the interface and omit bounds."
  unless h.inputs.head?.any (fun x => ["Self","ref<Self>"].contains x.ty) do
    Surface.syntaxError first "the first method input must be Self or &Self"
  return (h.renamed name).declaration

@[specialize] def rows (item : Parse α) : Parse (Array α) := do
  Surface.expect "<line>"
  manyWhile (·.text != "<eof>") (item <* Surface.expect "<line>")

def parameters : Parse (List String) := do
  return (← Logical.typeParameters).map (·.text)

def method (vis : List String) (name : String) (types members : List String) (inlineOpen : Bool) (d : Source.Declaration) : Source.Declaration :=
  let p := d.procedure.get!
  let procName := applied (name ++ "_" ++ p.name) types
  let openReceiver? := if inlineOpen then p.frame.entry.findSome? (fun
    | .slot f => some f.name | _ => none) else none
  let frame := {p.frame with openReceiver?, member := some ⟨name,p.name,members⟩}
  let words := vis ++ ["method",procName] ++ d.words.drop 2
  {exported := vis.isEmpty, header := {d.header with content := .text words}, procedure := some {p with name := procName,frame}}

/-- Bind a common prefix once as an ordinary input-only signature. -/
def common (scope : HeaderScope) (name : Token) : Parse (Array Token) := do
  if (← Surface.peek).text == "<line>" then return #[]
  let args ← takePrefix (fun t _ => !["<line>","<eof>"].contains t.text)
  let tokens := #[name.toSite.token "signature",name] ++ args.push ((← Surface.peek).toSite.token "<eof>")
  let (ts,_) ← liftM <| Logical.readNamed scope (← get).path tokens
  let sig := ts.extract 2 (ts.size-1)
  unless Logical.InputGroup.eligible sig do
    Surface.syntaxError name Logical.InputGroup.expected
  return Logical.InputGroup.contents sig

def protocol (scope : HeaderScope) (file : Option String) (vis : List String) : Parse (Array Source.Declaration) := do
  let name ← Logical.placeToken
  let types := "Self" :: (← parameters)
  let shared ← common scope name
  let declarations := (← rows (memberHeader scope file shared types)).toList
  let members := declarations.map (·.procedure.get!.name)
  unless !members.isEmpty && Vive.allDistinct (types ++ members) do
    Surface.syntaxError name "an interface needs distinct members and at least one method"
  return (declarations.map (method vis name.text types members scope.defaults.inlineOpen)).toArray

def declarationLine (file : Option String) (at_ : Token) (words : List String) : Source.Line :=
  ⟨at_.line,words,file,at_.column⟩

def assignment (file : Option String) : Parse Source.Line := do
  let name ← Logical.placeToken
  Surface.expect "="
  let worker ← Surface.peek
  let target ← parseWord ["<line>"]
  return declarationLine file worker [name.text,target]

/-- Resolve associated arguments and the receiver where they were written.
    The contract itself belongs to the method namespace. -/
def typeUse (params : List String) (stop : String) (contract : Bool) : Parse String := do
  let start ← get
  let raw ← typeOperand (parseWord [stop])
  let start := {start with typeName? := start.typeName?.map (TypeLookup.shadow (parameterSites start.tokens params))}
  typeSpelling (boundWord start (← get).pos raw contract)

def implementation (file : Option String) : Parse Source.Declaration := do
  let params ← parameters
  let name ← Surface.peek
  let spec ← typeUse params "for" true
  Surface.expect "for"
  let receiver ← typeUse params "<line>" false
  let body ← rows (assignment file)
  return {header := declarationLine file name (["impl",TypeNames.expandNotation spec,TypeNames.expandNotation receiver] ++ params),body}

def descriptor (file : Option String) (vis : List String) (name : Token) (contract : String) : Source.Declaration :=
  {exported := vis.isEmpty, header := declarationLine file name (vis ++ ["record",name.text,"dynamic",TypeNames.expandNotation contract])}

def namedDynamic (file : Option String) (vis : List String) : Parse (Array Source.Declaration) := do
  let name ← Logical.placeToken
  Surface.expect "="
  let site ← Surface.peek
  let contract ← typeUse [] "<line>" true
  Surface.expect "<line>"
  unless (← Surface.peek).text == "<eof>" do
    Surface.syntaxError (← Surface.peek) "For a closed choice, declare a variant and implement the interface on it."
  return #[descriptor file vis {site with text := name.text} contract]

def dynamic (scope : HeaderScope) (file : Option String) (vis : List String) : Parse (Array Source.Declaration) := do
  if (← Surface.peekAt 1).text == "=" then return ← namedDynamic file vis
  let name := (← Surface.peek).operandName.unquoted
  let defaults := {scope.defaults with inlineOpen := true}
  let methods ← protocol {scope with defaults} file vis
  return methods.push (descriptor file vis name name.text)

def parse (file : Option String) (isPrivate : Bool) (scope : HeaderScope := {}) : Parse (Array Source.Declaration) := do
  let t ← Surface.take
  let vis := if isPrivate then ["private"] else []
  match t.text with
  | "interface" => protocol scope file vis
  | "impl" =>
    unless isPrivate do Surface.syntaxError t "An implementation belongs to its receiver. Omit 'pub'."
    return #[← implementation file]
  | "dynamic" => dynamic scope file vis
  | _ => Surface.syntaxError t "expected an interface declaration"

end Vive.Surface.Frame.Interface
