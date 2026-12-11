-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeSyntax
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

/-- Visit declaration heads after the module header in source order.
    The caller can stop at the first match or collect the positions. -/
@[specialize] def visitHeads (ts : Array Token) (step : Nat → α → ForInStep α) (state : α)
    (i depth := 0) (head := false) : α :=
  if h : i+1 < ts.size then
    match if head then step i state else .yield state with
    | .done result => result
    | .yield state =>
      let t := ts[i].text
      let next := if t == "{" then depth+1 else if t == "}" then depth-1 else depth
      visitHeads ts step state (i+1) next (next == 0 && (t == ";" || t == "}"))
  else state
termination_by ts.size - i

def hasDeclarationHead (ts : Array Token) (test : Nat → Bool) : Bool :=
  visitHeads ts (fun i _ => if test i then .done true else .yield false) false

def valueTypeHead (ts : Array Token) (start : Nat) : Bool :=
  let i := headPosition ts start
  let name := ts[i]!.text
  name == "domain" || startsSum name ((ts[i+1]?.map (·.text)).getD "")

/-- Only declarations introduce value types. A field named sum
    has no bearing on the interpretation of a record. -/
def hasValueTypes (ts : Array Token) := hasDeclarationHead ts (valueTypeHead ts)

/-- Collect the positions once when a record field can have either
    layout. An independent place declaration settles the choice. -/
def valueHeads (ts : Array Token) : Array Nat :=
  visitHeads ts step #[]
where
  step (start : Nat) (heads : Array Nat) : ForInStep (Array Nat) :=
    if ts[headPosition ts start]!.text != "record" && placeDeclaration ts start then .done #[]
    else .yield (heads.push start)

/-- Names that the mixed reader would interpret as place records
    and names supplied exclusively by local value declarations. -/
structure DataNames where
  records : Std.HashSet String := {}
  values : Std.HashSet String := {}

def addDataName (ts : Array Token) (scalarRecords : Bool) (found : DataNames) (start : Nat) : DataNames :=
  let i := headPosition ts start
  let t := ts[i]!.text
  let name := (ts[i+1]?.map (·.text)).getD ""
  if t == "record" && recordHead ts i false scalarRecords Core.reservedTypeName then
    {found with records := found.records.insert name}
  else if (t == "record" || valueTypeHead ts start) && !Core.reservedTypeName name then
    {found with values := found.values.insert name}
  else found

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
  let heads := valueHeads ts
  let scalar := heads.any (valueTypeHead ts)
  let names := Thunk.mk fun _ => heads.foldl (addDataName ts scalar) {}
  let tags := Thunk.mk fun _ => knownTags? ts
  heads.any fun start =>
    let i := headPosition ts start
    let head := ts[i]!.text
    let after := (ts[i+1]?.map (·.text)).getD ""
    (after == "(" && validName head && usesType ts names.get.records tags .function (i+1) 0) ||
      (startsSum head after && usesType ts names.get.records tags .payload (i+2) 0) ||
      (head == "record" && scalar && usesType ts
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
