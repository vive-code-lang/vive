-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Entry
import Vive.Surface.Frame.Statements
import Vive.Surface.Preamble

namespace Vive.Surface.Frame

def Declaration.lower (d : Declaration) (path : String) (file : Option String) : Except String Source.Declaration := do
  return (← Frame.lower path file {header := d.header, procedure := some d.procedure} d.body)[0]!

/-- The declaring module supplies the empty value through an ordinary checked constructor. -/
def elaborateDeclaration (calls : Callables) (shapes : RecordShapes) (d : Source.Declaration) :
    Except String (Array Source.Declaration) := do
  let some (_,fields) := d.emptyValue? | Interface.elaborate calls d
  let (_,_, kind :: ty :: tail) := Source.recordModifiers d.words | d.header.problem "expected a nominal declaration"
  let file := d.header.file
  let path := file.getD "<source>"
  let (initializer,body) ← match kind with
    | "record" =>
      let defaults := String.join (fields.map fun (k,n) => ", " ++ k ++ ": " ++ toString n)
      pure (" = .(..0" ++ defaults ++ ")","")
    | "variant" =>
      let arms := Core.Syntax.Variants.declaredArms (Source.recordMembers tail).fields
      let some (tag :: payload) := arms.head?
        | d.header.problem "derive zero needs a variant case"
      let params ← if payload.isEmpty then pure [] else shapes.fields ty (some tag)
      let args := params.zipIdx.map fun ((_,t),i) => (s!"item{i}",t)
      let values := args.map fun (n,t) => s!"  using on fail {n}:{t} = ..0"
      let inject := String.intercalate " " (["  inject result",tag] ++ args.map Prod.fst)
      pure ("",String.intercalate "\n" (values ++ [inject]))
    | _ => d.header.problem "expected a private product or variant"
  let name := Callables.zeroFactory ty
  let text := "fn " ++ name ++ "() -> result:" ++ ty ++ initializer
  let tokens ← lexFrame path text d.header.number
  let h ← Logical.parseTokens path file tokens {} {} ""
  let h := {h with declaration := {h.declaration with emptyValue? := some (ty,fields)}}
  let helper ← Logical.lower path file h body (d.header.number + 1) shapes calls
  return #[d] ++ helper

def headPosition (ts : Array Token) (start : Nat) :=
  if ts[start]!.text == "pub" then start+1 else start

/-- Recognize a type argument or a reserved Core type among the
    fields preceding this record's closing brace. -/
def hasCoreField (ts : Array Token) (i : Nat) : Bool :=
  if h : i < ts.size then
    let word := ts[i].text
    word != "}" && (word == "<" || (ts[i-1]!.text == ":" && Core.reservedTypeName word) || hasCoreField ts (i+1))
  else false
termination_by ts.size - i

def recordHead (ts : Array Token) (i : Nat) (resource scalarRecords : Bool) :=
  let marker := ts[i+2]?.map (·.text) |>.getD ""
  ["<","anchored","paired","derive","align","repr","allocator","dispose"].contains marker ||
    (marker == "{" && (resource || !scalarRecords || hasCoreField ts (i+3)))

def placeHead (ts : Array Token) (start : Nat) (scalarRecords places : Bool) : Bool :=
  let i := headPosition ts start
  let t := ts[i]!.text
  let after := ts[i+1]?.map (·.text) |>.getD ""
  if t == "proc" then after != "("
  else if !places then false
  else if t == "import" then after.startsWith "\""
  else if t == "record" || t == "resource" then recordHead ts i (t == "resource") scalarRecords
  else (t == "impl" && after == "<") || (t == "signature" && after == ":") ||
    (placeKeywords.contains t && Identifier.valid after)

/-- A value declaration and a place declaration can share one lexical
    module. Parentheses after `fn` still name an ordinary function called fn. -/
def placeDeclaration (ts : Array Token) (start : Nat) (scalarRecords := true) :=
  placeHead ts start scalarRecords true

/-- Inspect declarations after the module header, skipping tokens inside bodies. -/
def hasDeclarationHead (ts : Array Token) (test : Nat → Bool) : Bool :=
  walk 0 0 false
where
  walk (i depth : Nat) (head : Bool) : Bool :=
    if h : i + 1 < ts.size then
      if head && test i then true
      else
        let t := ts[i].text
        let next := if t == "{" then depth+1 else if t == "}" then depth-1 else depth
        walk (i+1) next (next == 0 && (t == ";" || t == "}"))
    else false
  termination_by ts.size - i

def hasPlaceHead (ts : Array Token) (places : Bool) : Bool :=
  hasDeclarationHead ts (placeHead ts · true places)

/-- A value type declaration selects scalar records. A local or a field
    named sum has no bearing on the interpretation of a record. -/
def hasValueTypes (ts : Array Token) : Bool :=
  hasDeclarationHead ts fun start =>
    let i := headPosition ts start
    let name := ts[i]!.text
    name == "domain" || startsSum name ((ts[i+1]?.map (·.text)).getD "")

def typedHeads (ts : Array Token) := hasPlaceHead ts true

def explicitModule (source : String) := (Preamble.name? source).isSome

def isModule (source : String) : Bool :=
  explicitModule source ||
    ((Preamble.name? source false).isSome && (lexFrame "" source 1).toOption.any typedHeads)

def moduleName (path source : String) : Except String String :=
  match Preamble.name? source <|> Preamble.name? source false with
  | some name => pure name
  | none => pure (((_root_.System.FilePath.mk path).fileStem).getD path)

/-- Keep located procedure tokens until the loader has bound the file's imports.
    Package admission may remove logical import declarations, so identify each
    body by its declaration site. -/
structure Pending where
  unit : Source.Module
  ordinary : Bool := false
  sourceModule : Option String := none
  bodies : Std.HashMap (Nat × Nat) Body := {}
  deriving Inhabited

def Pending.add (p : Pending) (d : Source.Declaration) (body : Option Body := none) : Pending :=
  let bodies := body.elim p.bodies fun b => p.bodies.insert (d.header.number,d.header.column) b
  {p with unit := {p.unit with declarations := p.unit.declarations.push d}, bodies}

def Pending.addEntries (p : Pending) (xs : List Entry) : Pending :=
  xs.foldl (fun a x => a.add x.declaration x.body) p

def readDeclaration (p : Pending) (ordinary : Bool) : Parse Pending := do
  return p.addEntries (← readEntries p.unit.file ordinary)

open scoped Pass.Recursion in
def readDeclarations (file : Option String) (ordinary : Bool) : Parse Pending := do
  let mut out : Pending := {unit := {file},ordinary}
  while (← Surface.peek).text != "<eof>" do
    out := out.addEntries (← readEntries file ordinary)
  return out

def moduleUnit (file : Option String) : Parse (String × Pending) := do
  let frame ← Surface.accept "frame"
  Surface.expect "module"
  let name ← Surface.reference
  Surface.expect ";"
  return (name.text,← readDeclarations file (!frame))

def readModule (path source : String) (file : Option String := none) : Except String (String × Pending) := do
  return (← Pass.finish (moduleUnit file) {path,tokens := ← lexFrame path source 1}).1

end Vive.Surface.Frame
