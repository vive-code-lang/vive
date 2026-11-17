-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
-- Internal experiment only: no production parser hook, defaults, or mode inference.
import Lean
import Vive.Surface.Frame.Operands
import Vive.Surface.Elaboration.Solver
import Vive.Source.Syntax

open Lean Vive Vive.Surface

namespace PrivateTypeExperiment

structure Parameter where
  token : Token
  mode : String
  annotation : Option String
  deriving Inhabited

structure Header where
  line : Nat
  params : Array Parameter
  deriving Inhabited

structure Known where
  type : Ty
  declaration : Token
  origin : String
  deriving Inhabited

structure Equality where
  caller : String
  actual : Token
  parameter : Nat
  known : Known
  deriving Inhabited

private def physical (spelling : String) : Ty :=
  if spelling == "word" then .rawWord else .named spelling

private def readHeader : Parse (Array Parameter) := do
  expect "private"; expect "fn"; expect "tree_words"; expect "("
  let mut params := #[]
  unless (← peek).text == ")" do
    repeat
      let mode ← if ← accept "edit" then pure "edit" else pure ""
      let token ← identifier
      let annotation ← if ← accept ":" then some <$> Frame.parseWord [",",")"] else pure none
      params := params.push ⟨token,mode,annotation⟩
      unless ← accept "," do break
  expect ")"; expect "<eof>"
  unless params.size == 2 && params[0]!.token.text != params[1]!.token.text do
    syntaxError (← peek) "experiment requires two distinct private parameters"
  return params

private def readCall : Parse (Array Token) := do
  expect "call"; expect "tree_words"
  let mut actuals := #[]
  while (← peek).text != "->" do
    actuals := actuals.push (← identifier)
  expect "->"; discard identifier; discard identifier; expect "<eof>"
  return actuals

private def parseLine (path text : String) (line : Nat) (p : Parse α) : Except String α := do
  return (← Pass.finish p {path,tokens := ← lexFrame path text line}).1

private def seed (path : String) (line : Nat) (text origin : String)
    (frame : Source.Signature) (known : Std.HashMap String Known) : Except String (Std.HashMap String Known) := do
  let tokens ← lexFrame path text line
  let mut out := known
  unless frame.entry.length == frame.formals.length do
    failAt path (Site.atPosition line 1) "S_UNSUPPORTED" "only ordinary explicitly typed places are experimental evidence"
  for formal in frame.formals do
    let token := (tokens.find? (·.text == formal.name)).getD tokens[0]!
    let some type := formal.type | failAt path token.toSite "S_INFERENCE" "caller places must have explicit types"
    if out.contains formal.name then failAt path token.toSite "S_DUPLICATE" "duplicate explicit caller place"
    out := out.insert formal.name ⟨physical type,token,origin⟩
  return out

private def collect (path source : String) : Except String (Header × Array Equality) := do
  unless source.toList.all (fun c => c.toNat < 128) do
    throw "S_UNSUPPORTED: the internal insertion experiment accepts ASCII inputs only"
  let mut header : Option Header := none
  let mut caller : Option String := none
  let mut known : Std.HashMap String Known := {}
  let mut equalities := #[]
  for (text,index) in (source.splitOn "\n").zipIdx do
    let line := index+1
    let words := Source.tokens text
    let site := Site.atPosition line 1
    if words.isEmpty then continue
    if ["places","places:","signature","implements","include","import"].contains (words.head!) then
      failAt path site "S_UNSUPPORTED" "defaults, includes and inherited signatures are outside this experiment"
    if words.head? == some "fn" || words.take 2 == ["private","fn"] || words.take 2 == ["policy","fn"] then
      if header.isSome || caller.isSome then failAt path site "S_UNSUPPORTED" "one private logical helper is supported"
      let params ← parseLine path text line readHeader
      header := some ⟨line,params⟩
      continue
    let raw := if ["private","policy"].contains words.head! then words.drop 1 else words
    if let "proc" :: name :: rest := raw then
      if caller.isSome then failAt path site "S_UNSUPPORTED" "nested physical declarations are unsupported"
      let signature ← Source.Signature.parse (if rest.head? == some "cold" then rest.drop 1 else rest)
      known ← seed path line text "formal" signature {}
      caller := some name
      continue
    if words == ["end"] then
      caller := none
      known := {}
      continue
    if words.head? == some "locals" then
      unless caller.isSome do failAt path site "S_UNSUPPORTED" "locals require a physical caller"
      let signature ← Source.Signature.parse (["in"] ++ words.drop 1 ++ ["ok","=","err","="])
      known ← seed path line text "local" signature known
      continue
    if words.take 2 == ["call","tree_words"] then
      let some owner := caller | failAt path site "S_UNSUPPORTED" "recursive/unscoped helper calls are unsupported"
      let actuals ← parseLine path text line readCall
      unless actuals.size == 2 do failAt path site "S_SIGNATURE" "helper call arity differs"
      for i in [:actuals.size] do
        let actual := actuals[i]!
        let some evidence := known[actual.text]? |
          failAt path actual.toSite "S_INFERENCE" "helper actual needs an explicitly typed caller place"
        equalities := equalities.push ⟨owner,actual,i,evidence⟩
  let some selected := header | throw "S_INFERENCE: missing private tree_words header"
  return (selected,equalities)

private def solve (path : String) (header : Header) (equalities : Array Equality) : Except String (Array Ty) := do
  let action : Elaboration.Solve (Array Ty) := do
    let mut cells := #[]
    for p in header.params do
      cells := cells.push (← Elaboration.fresh (p.annotation.map physical))
    for eq in equalities do
      let ground ← Elaboration.fresh (some eq.known.type)
      Elaboration.unify eq.actual.toSite cells[eq.parameter]! ground
    let mut types := #[]
    for i in [:header.params.size] do
      let p := header.params[i]!
      let type ← Elaboration.known p.token.toSite cells[i]! "unresolved private type hole; annotate explicitly"
      unless type == .rawWord do
        Elaboration.atSite p.token.toSite "S_UNSUPPORTED" "only exact physical word types can be materialized in this experiment"
      types := types.push type
    return types
  return (← Pass.finish action {env := {},path}).1

private def siteJson (site : Site) : Json :=
  Json.mkObj [("line",toJson site.line),("column",toJson site.column)]

private def materialize (source : String) (header : Header) : String := Id.run do
  let mut lines := (source.splitOn "\n").toArray
  let mut text := lines[header.line-1]!
  -- Reverse original token order: inserting after a later name cannot shift an earlier column.
  for p in header.params.reverse do
    if p.annotation.isNone then
      let stop := p.token.column-1+p.token.text.utf8ByteSize
      text := text.extract ⟨0⟩ ⟨stop⟩ ++ ":word" ++ text.extract ⟨stop⟩ text.endPos
  lines := lines.set! (header.line-1) text
  return String.intercalate "\n" lines.toList

private def infer (path source : String) : Except String (String × Json) := do
  let (header,equalities) ← collect path source
  let types ← solve path header equalities
  let parameters := header.params.zip types |>.map fun (p,type) => Json.mkObj [
    ("name",toJson p.token.text),("type",toJson type.spelling),("mode",toJson p.mode),
    ("inferred",toJson p.annotation.isNone),("site",siteJson p.token.toSite)]
  let constraints := equalities.map fun eq => Json.mkObj [
    ("caller",toJson eq.caller),("actual",toJson eq.actual.text),
    ("parameter",toJson header.params[eq.parameter]!.token.text),
    ("type",toJson eq.known.type.spelling),("call_site",siteJson eq.actual.toSite),
    ("declaration_site",siteJson eq.known.declaration.toSite),("origin",toJson eq.known.origin)]
  return (materialize source header,Json.mkObj [
    ("status",toJson "solved"),("scope",toJson "internal private call-site type-hole experiment"),
    ("input",toJson path),("inferredparams",Json.arr parameters),("constraints",Json.arr constraints),
    ("limits",toJson "exact physical word types only; no mode, exit, ownership, loan or ABI inference")])

end PrivateTypeExperiment

def main (args : List String) : IO UInt32 := do
  let [input,output] := args | do
    IO.eprintln "expected INPUT OUTPUT"
    return (2 : UInt32)
  try
    if ← (System.FilePath.mk output).pathExists then
      IO.eprintln "output already exists; choose a fresh path"
      return (2 : UInt32)
    let source ← IO.FS.readFile input
    match PrivateTypeExperiment.infer input source with
    | .error error =>
      IO.eprintln (Json.compress (Json.mkObj [("status",toJson "refused"),("error",toJson error)]))
      return (1 : UInt32)
    | .ok (text,summary) =>
      IO.FS.writeFile output text
      IO.println summary.compress
      return (0 : UInt32)
  catch error =>
    IO.eprintln s!"{error}"
    return (1 : UInt32)
