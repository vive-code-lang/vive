-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Scalar
import Vive.Surface.Syntax.Bounds
import Vive.Surface.Frame.Data
import Vive.Surface.Frame.Dimensions
import Vive.Surface.Frame.Logical.Parameters
import Vive.Core.Syntax.Alternatives

/-! Braced nominal declarations enter the Core nominal table with
    their representation, storage, disposal and mobility annotations. -/
namespace Vive.Surface.Frame.Nominal
open Parser (manyWhile)
open Data (declarationLine)

def nameStops := ["{","=","anchored","paired","align","repr","allocator","dispose","derive"]

def setting (kw : String) : Parse (List String) := do
  if ← Surface.accept kw then return [kw,(← Surface.take).text]
  return []

def allocator : Parse (List String) := do
  unless ← Surface.accept "allocator" do return []
  Surface.expect "c"
  return ["allocator","c",(← Surface.identifier).text,(← Surface.identifier).text]

def disposer : Parse (List String) := do
  unless ← Surface.accept "dispose" do return []
  let effect ← Surface.accept "clobbers_fp"
  let worker ← Surface.accept "via"
  unless worker do Surface.expect "c"
  let mode := if effect then ["clobbers_fp"] else []
  return "dispose" :: mode ++ [if worker then "via" else "c",(← Surface.identifier).text]

def ownership (kind : String) (unmarked : Bool) (words : List String) : Parse (List String) := do
  if ← Surface.accept "anchored" then
    let marker := if kind == "variant" then "sealed" else "private"
    let given := if unmarked then marker :: words else words
    let anchor ← parseWord ["via","derive","{"]
    return given ++ ["anchored",anchor] ++ (← setting "via")
  if ← Surface.accept "paired" then return words ++ ["paired",(← Surface.take).text,(← Surface.take).text]
  return words

def settings (kind name : String) (modifier : List String) : Parse (List String) := do
  let words := modifier ++ [kind,name] ++ (← setting "repr") ++ (← setting "align") ++ (← allocator) ++ (← disposer)
  ownership kind modifier.isEmpty words

def deriveSpec (name : String) : Parse String := do
  if name != "zero" then return name
  unless ← Surface.accept "(" do return name
  let fields ← parseWord [")"]
  Surface.expect ")"
  return "zero(" ++ fields ++ ")"

def deriveName : Parse String := do
  let name ← Surface.identifier
  let spec ← deriveSpec name.text
  discard <| Surface.accept ","
  return spec

def derives : Parse (List String) := do
  if ← Surface.accept "derive" then return "derive" :: (← manyWhile (·.text != "{") deriveName).toList
  return []

def adjacentNames (t next : Token) : Bool :=
  Identifier.valid t.text true && Identifier.valid next.text true

/-- A comma ends a field group. A type on its own denotes an anonymous field. -/
def payloadGroup : Parse (List String) := do
  let names ← Parser.takePrefix adjacentNames
  let field ← typeOperand (parseWord [",",")"])
  unless names.isEmpty || field.contains ':' do
    syntaxError (← Surface.peek) "expected a shared payload type after ':' or a comma between types"
  return Source.sharedTypes (names.toList.map (·.text) ++ [field])

def payloads : Parse (List String) := do
  if (← Surface.peek).text == "(" then return (← Parser.parens payloadGroup).toList.flatten
  return []

def fields (xs : List String) : List String :=
  xs.zipIdx.map fun (arg,i) => if arg.contains ':' then arg else s!"field{i}:{arg}"

/-- A comma starts the next arm or closes the alternatives when it trails. -/
def arm : Parse (List String) := do
  let tag ← Surface.take
  let args ← payloads
  unless (← Surface.accept ",") || (← Surface.peek).text == "}" do Surface.expect "}"
  return tag.text :: fields args

def selectedPrefix : Parse (List String) := do
  if (← Surface.peekAt 1).text == "(" then
    let fields ← Logical.openingTarget
    return fields.1 :: "(" :: fields.2 ++ [")"]
  return []

def member : Parse (List String) := do
  let leading ← Parser.takePrefix fun t next =>
    (Source.RecordMembers.isMarker t.text && next.text != ":" && next.text != "(") ||
    adjacentNames t next
  let selectors ← selectedPrefix
  let field ← typeOperand (parseWord [";","}"])
  unless field.contains ':' do syntaxError (← Surface.peek) "expected a type before the field terminator"
  let words := leading.toList.map (·.text) ++ selectors ++ [field]
  unless (Source.RecordMembers.expand [] [] (Source.RecordMembers.selections words).1).isSome do
    syntaxError (← Surface.peek) "expected a field group; type a leading reserved name directly"
  Surface.expect ";"
  return words

def dataWords (kind : String) (groups : List (List String)) :=
  if kind == "variant" && !groups.isEmpty then "=" :: List.intercalate ["|"] groups else groups.flatten

def packedWords (name : String) (fields : List String) := "type" :: name :: "packed" :: fields

def members (kind : String) : Parse (List String) := do
  Surface.expect "{"
  let items ← manyWhile (·.text != "}") (if kind == "variant" then arm else member)
  Surface.expect "}"
  return dataWords kind items.toList

def alias (name : String) : Parse (List String) := do
  Surface.expect "="
  let target ← typeOperand (parseWord [";"])
  Surface.expect ";"
  return ["type",name,"=",target]

def definition (kind name : String) (modifier : List String) : Parse (List String) := do
  if kind == "type" then return ← alias name
  if kind == "packed" then return packedWords name (← members kind)
  let words ← settings kind name modifier
  let traits ← derives
  return words ++ (← members kind) ++ traits

/-- Attach an initializer to its field group, whether adjacent or spaced. -/
def initializedFields (words : List String) (ty? : Option String := none) : List String :=
  if !words.any (·.contains '=') then words else
    join (words.flatMap fun w => ((w.replace "=" " = ").splitOn " ").filter (!·.isEmpty))
where
  field (name val : String) :=
    let name := if name.contains ':' || name.startsWith ".." then name else ty?.elim name fun ty => name ++ ":" ++ ty
    name ++ "=" ++ val
  join : List String → List String
    | key :: "=" :: "-" :: val :: rest => field key ("-" ++ val) :: join rest
    | key :: "=" :: val :: rest => field key val :: join rest
    | key :: rest => key :: join rest
    | [] => []

private def integerLiteral? (val : String) : Option Int := do
  let neg := val.startsWith "-"
  let n ← number.value? (if neg then val.drop 1 else val)
  return if neg then -(n : Int) else n

private def fieldDefault? (val : String) : Option Int :=
  integerLiteral? val <|> integerMember? val

private def initializer (header : Source.Line) (field : String) : Except String (Option (String × Int)) := do
  if !field.contains '=' then return none
  let [member,value] := field.splitOn "=" | header.problem "invalid integer field default"
  unless member.contains ':' do header.problem "a field default needs a type"
  let some n := fieldDefault? value | header.problem "invalid integer field default"
  return some (member.takeWhile (· != ':'),n)

def emptyMarker (s : String) := s == "zero" || s.startsWith "zero("

/-- Named initializers here belong only to the private empty value.
    Ordinary constructors retain their declared field defaults. -/
private def readEmpty (header : Source.Line) (derives : List String) :
    Except String (Option (List (String × Int)) × List String) := do
  let (before, rest) := derives.span (!emptyMarker ·)
  let arg :: tail := rest | return (none, derives)
  let rest := fun after => if before ++ after == ["derive"] then [] else before ++ after
  let spec := match arg,tail with
    | "zero", opts :: next => if opts.startsWith "(" then ("zero" ++ opts) :: next else []
    | "zero", [] => []
    | _,_ => arg :: tail
  if spec.isEmpty then return (some [], rest tail)
  let (items, ends) := spec.span (fun item => !item.endsWith ")")
  let end_ :: after := ends | header.problem "expected ')' after empty fields"
  let body := ((" ".intercalate (items ++ [end_])).drop 5).dropRight 1
  let values ← (body.splitOn ",").mapM fun t => do
    let [k,v] := t.splitOn ":" | header.problem "expected name: literal in derive zero"
    let k := k.trim
    unless Identifier.valid k true do header.problem "expected a field name in derive zero"
    let some n := fieldDefault? v.trim | header.problem "expected an integer literal in derive zero"
    return (k,n)
  return (some values, rest after)

/-- Core uses a distinct field identity for each payload position. -/
private def payloadFields (fields : List String) : List String :=
  (Core.Syntax.Variants.alternatives (fields.drop 1)).flatMap fun arm => match arm with
    | tag :: payload => Source.groupTypes id (fun w suffix =>
        tag ++ "." ++ (if w.contains ':' then w else w ++ suffix)) payload ""
    | [] => []

/-- Expand field groups for constructor metadata. Preserve the ordinary
    declaration spelling for type resolution and layout admission. -/
def declaration (header : Source.Line) (words : List String) : Except String Source.Declaration := do
  let build := fun fields => {header with content := .text (TypeNames.dataNotation fields)}
  let (opaque_,_,kind :: raw :: tail) := Source.recordModifiers words | return {header := build words}
  if kind == "domain" then
    let path := header.file.getD "<source>"
    let tokens ← lexFrame path (" ".intercalate words) header.number
    let (bound,_) ← Pass.finish (Parser.domainWords <* Surface.expect "<eof>") {path,tokens}
    return {header := {header with content := .text bound}}
  let variant := kind == "variant"
  let initialized := fun (w : String) => w != "=" && w.contains '='
  unless (kind == "record" || kind == "resource" || variant) && tail.any (fun w => emptyMarker w || initialized w) do
    return {header := build words}
  let members := Source.recordMembers tail
  let (empty, derives) ← readEmpty header members.derives
  if variant then
    if empty.any (!·.isEmpty) then header.problem "derive zero fills the first case of a variant"
  else if empty.isSome && (kind == "resource" || !opaque_ || members.allocator.isSome || members.anchor.isSome || members.paired.isSome) then
    header.problem "derive zero needs an opaque owned product"
  let settings := words.take (words.length - members.fields.length - members.derives.length)
  let mut defaults := []
  let mut fields := members.fields
  if fields.any initialized then
    let typed := if variant then payloadFields fields else members.productFields
    defaults ← typed.filterMapM (initializer header)
    fields := fields.map fun w => if w == "=" then w else w.takeWhile (· != '=')
  return {header := build (settings ++ fields ++ derives),
          fieldDefaults? := if defaults.isEmpty then none else some defaults,
          emptyValue? := empty.map (raw, ·)}

def parse (file : Option String) (modifier : List String) : Parse Source.Declaration := do
  let start := (← get).pos
  let kind ← Surface.take
  let name ← parseWord nameStops
  let words ← definition kind.text name modifier
  let d ← liftM (declaration (declarationLine file kind []) words)
  let end_ ← get
  return (Dimension.constants (end_.tokens.extract start end_.pos)).declaration d

end Vive.Surface.Frame.Nominal
