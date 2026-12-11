-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeConstructors
import Vive.Source.HeaderKinds
import Vive.Surface.Preamble
import Vive.Surface.Intrinsic

/-! Recognize place declarations in a mixed module from the lexical
    heads alone. The full parser validates each selected declaration. -/
namespace Vive.Surface.Frame

def headPosition (ts : Array Token) (start : Nat) :=
  if ts[start]!.text == "pub" then start+1 else start

/-- Recognize a type argument or a reserved Core type among the
    fields preceding this record's closing brace. -/
def hasCoreField (ts : Array Token) (i : Nat) (coreType : String → Bool) : Bool :=
  if h : i < ts.size then
    let word := ts[i].text
    word != "}" && (word == "<" || (ts[i-1]!.text == ":" && coreType word) || hasCoreField ts (i+1) coreType)
  else false
termination_by ts.size - i

def recordHead (ts : Array Token) (i : Nat) (resource scalarRecords : Bool) (coreType : String → Bool) :=
  let marker := ts[i+2]?.map (·.text) |>.getD ""
  ["<","anchored","paired","derive","align","repr","allocator","dispose"].contains marker ||
    (marker == "{" && (resource || !scalarRecords || hasCoreField ts (i+3) coreType))

def placeHead (ts : Array Token) (start : Nat) (scalarRecords places : Bool)
    (coreType := Core.reservedTypeName) : Bool :=
  let i := headPosition ts start
  let t := ts[i]!.text
  let after := ts[i+1]?.map (·.text) |>.getD ""
  if t == "proc" then after != "("
  else if !places then false
  else if t == "import" then after.startsWith "\""
  else if t == "record" || t == "resource" then recordHead ts i (t == "resource") scalarRecords coreType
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

/-- A value type declaration selects scalar records. A local or a field
    named sum has no bearing on the interpretation of a record. -/
def hasValueTypes (ts : Array Token) : Bool :=
  hasDeclarationHead ts fun start =>
    let i := headPosition ts start
    let name := ts[i]!.text
    name == "domain" || startsSum name ((ts[i+1]?.map (·.text)).getD "")

/-- Names that the mixed reader would interpret as place records
    and names supplied exclusively by local value declarations. -/
structure DataNames where
  records : Std.HashSet String := {}
  values : Std.HashSet String := {}

/-- A value field can select the layout of its containing record.
    A field named sum does not introduce a type. A primitive spelling
    can still name a place type when a value declaration shadows it. -/
def dataNames (ts : Array Token) (scalarRecords : Bool) (i := 0) (found : DataNames := {}) : DataNames :=
  if h : i+1 < ts.size then
    let t := ts[i].text
    let name := ts[i+1].text
    let record := t == "record" && recordHead ts i false scalarRecords Core.reservedTypeName
    let data := t == "record" || t == "domain" || (startsSum t name && ts[i+2]?.any (·.text == "{"))
    let names := if record then {found with records := found.records.insert name}
      else if data && !Core.reservedTypeName name then {found with values := found.values.insert name}
      else found
    dataNames ts scalarRecords (i+1) names
  else found
termination_by ts.size - i

/-- An outcome tag can also be written as a call. Such a call
    alone cannot choose the layout of a record with the same name. -/
def sumTags (ts : Array Token) (i depth := 0) (tags : Std.HashSet String := {"Ok","Err"}) : Std.HashSet String :=
  if h : i+1 < ts.size then
    let t := ts[i].text
    let enter := t == "{" && startsSum ts[i-2]!.text ts[i-1]!.text
    let next := if depth == 0 then (if enter then 1 else 0) else
      if t == "(" then depth+1 else if t == ")" || t == "}" then depth-1 else depth
    let tags := if depth == 1 && validName t then tags.insert t else tags
    sumTags ts (i+1) next tags
  else tags
termination_by ts.size - i

/-- Imports can supply contextual tags whose declarations are in
    another source file. Only a closed module has a complete tag set. -/
def knownTags? (ts : Array Token) : Option (Std.HashSet String) :=
  if ts.any (·.text == "import") then none else some (sumTags ts)

/-- A fresh, unannotated binding gives its constructor no outcome
    context. A typed binding, return or argument can supply one. -/
def inferredBinding (ts : Array Token) (i : Nat) : Bool :=
  ts[i-1]!.text == ":=" && ["{",";","}"].contains ts[i-3]!.text

inductive TypeSite where
  | function | field | payload
  deriving DecidableEq

/-- In a record, parentheses after a label can select nested fields.
    In a sum, the type names appear inside case parentheses.
    Only a function can use a constructor as an expression. -/
def usesType (ts : Array Token) (names : Std.HashSet String) (tags : Thunk (Option (Std.HashSet String)))
    (site : TypeSite) (i depth : Nat) : Bool :=
  if h : i+1 < ts.size then
    let t := ts[i].text
    let before := ts[i-1]!.text
    let after := ts[i+1].text
    let call := site == .function && after == "("
    let reference := before != "." && after != "." &&
      (if site == .payload then depth > 1 else before == ":" || before == "->" || call ||
        (before == "[" && ts[i-2]!.text == "Result") || (before == "," && after == "]"))
    let next := if t == "{" || t == "(" then depth+1
      else if t == "}" || t == ")" then depth-1 else depth
    (reference && names.contains t && (!call || inferredBinding ts i ||
      tags.get.any (fun labels => !labels.contains t))) ||
      (!(next == 0 && (t == ";" || t == "}")) && usesType ts names tags site (i+1) next)
  else false
termination_by ts.size - i

/-- A function or a sum can name a value record. A field also links
    two types when the containing record or the field itself requires
    a value layout. -/
def hasValueRecord (ts : Array Token) : Bool :=
  let names := Thunk.mk fun _ => dataNames ts (hasValueTypes ts)
  let tags := Thunk.mk fun _ => knownTags? ts
  hasDeclarationHead ts fun start =>
    let i := headPosition ts start
    let head := ts[i]!.text
    let after := (ts[i+1]?.map (·.text)).getD ""
    (after == "(" && validName head && usesType ts names.get.records tags .function (i+1) 0) ||
      (startsSum head after && usesType ts names.get.records tags .payload (i+2) 0) ||
      (head == "record" && usesType ts
        (if names.get.records.contains after then names.get.values else names.get.records) tags .field (i+2) 0)

/-- A bare record of integers or Booleans can serve a value declaration.
    Other place syntax still selects the mixed reader. Without a local
    value use, these records keep their physical layout for importers. -/
def hasPlaceHead (ts : Array Token) (places : Bool) : Bool :=
  let values := Thunk.mk fun _ => hasValueRecord ts
  let field := fun n => Core.reservedTypeName n &&
    (!(Intrinsic.boolean n || (Intrinsic.integer? n).isSome) || !values.get)
  hasDeclarationHead ts (placeHead ts · true places field)

def typedHeads (ts : Array Token) := hasPlaceHead ts true

def explicitModule (source : String) := (Preamble.name? source).isSome

def isModule (source : String) : Bool :=
  explicitModule source ||
    ((Preamble.name? source false).isSome && (lexFrame "" source 1).toOption.any typedHeads)

def moduleName (path source : String) : String :=
  match Preamble.name? source <|> Preamble.name? source false with
  | some name => name
  | none => ((_root_.System.FilePath.mk path).fileStem).getD path

end Vive.Surface.Frame
