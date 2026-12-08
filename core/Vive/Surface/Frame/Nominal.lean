-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Data
import Vive.Surface.Frame.Logical.Parameters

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
  Surface.expect "c"
  return ["dispose", "c", (← Surface.identifier).text]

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

def deriveName : Parse String := do
  let name ← Surface.identifier
  discard <| Surface.accept ","
  return name.text

def derives : Parse (List String) := do
  if ← Surface.accept "derive" then return "derive" :: (← manyWhile (·.text != "{") deriveName).toList
  return []

def payloads : Parse (List String) := do
  if (← Surface.peek).text == "(" then return ← parseArguments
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
    (Identifier.valid t.text true && Identifier.valid next.text true)
  let selectors ← selectedPrefix
  let field ← parseWord [";","}"]
  unless field.contains ':' do syntaxError (← Surface.peek) "expected a type before the field terminator"
  let words := leading.toList.map (·.text) ++ selectors ++ [field]
  unless (Source.RecordMembers.expand [] [] (Source.RecordMembers.selections words).1).isSome do
    syntaxError (← Surface.peek) "expected a field group; type a leading reserved name directly"
  Surface.expect ";"
  return words

def dataWords (kind : String) (groups : List (List String)) :=
  if kind == "variant" && !groups.isEmpty then "=" :: List.intercalate ["|"] groups else groups.flatten

/-- Request the ordinary C layout and both value permissions at record admission. -/
def structWords (modifier : List String) (name : String) (fields : List String) :=
  modifier ++ ["record",name,"repr","C"] ++ fields ++ ["derive","copy","forget"]

def packedWords (name : String) (fields : List String) := "type" :: name :: "packed" :: fields

def members (kind : String) : Parse (List String) := do
  Surface.expect "{"
  let items ← manyWhile (·.text != "}") (if kind == "variant" then arm else member)
  Surface.expect "}"
  return dataWords kind items.toList

def alias (name : String) : Parse (List String) := do
  Surface.expect "="
  let target ← parseWord [";"]
  Surface.expect ";"
  return ["type",name,"=",target]

def definition (kind name : String) (modifier : List String) : Parse (List String) := do
  if kind == "type" then return ← alias name
  if kind == "packed" then return packedWords name (← members kind)
  if kind == "struct" then
    let alignment ← setting "align"
    return structWords modifier name (alignment ++ (← members kind))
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

private def initializer (header : Source.Line) (field : String) : Except String (Option (String × Int)) := do
  if !field.contains '=' then return none
  let [member,value] := field.splitOn "=" | header.problem "invalid integer field default"
  unless member.contains ':' do header.problem "a field default needs a type"
  let neg := value.startsWith "-"
  let some n := number.value? (if neg then value.drop 1 else value)
    | header.problem "invalid integer field default"
  return some (member.takeWhile (· != ':'),if neg then -(n : Int) else n)

/-- Expand field groups for constructor metadata. Preserve the ordinary
    declaration spelling for type resolution and layout admission. -/
def declaration (header : Source.Line) (words : List String) : Except String Source.Declaration := do
  let build := fun fields => {header with content := .text (TypeNames.dataNotation fields)}
  let (_,_,kind :: _ :: tail) := Source.recordModifiers words | return {header := build words}
  if kind != "record" || !tail.any (·.contains '=') then return {header := build words}
  let members := Source.recordMembers tail
  let defaults ← members.productFields.filterMapM (initializer header)
  let settings := words.take (words.length - members.fields.length - members.derives.length)
  let fields := members.fields.map fun w => w.takeWhile (· != '=')
  return {header := build (settings ++ fields ++ members.derives),fieldDefaults? := some defaults}

def parse (file : Option String) (modifier : List String) : Parse Source.Declaration := do
  let kind ← Surface.take
  let name ← parseWord nameStops
  let words ← definition kind.text name modifier
  liftM (declaration (declarationLine file kind []) words)

end Vive.Surface.Frame.Nominal
