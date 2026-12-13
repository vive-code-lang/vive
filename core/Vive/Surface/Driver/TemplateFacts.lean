-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.Files
import Vive.Source.Rows.Tokens
import Vive.Surface.Driver.CallJson
import Vive.Surface.Driver.FrameSignature
import Vive.Surface.Frame.Family.Render
import Vive.Surface.Frame.Family.StaticWord

namespace Vive.Surface.Driver
open Lean

private def roleFacts (r : Frame.PlaceTypes) (spell : String → String) : Json :=
  let named := r.named.toList.map fun (name,ty) =>
    let row := Json.mkObj <| [("type",toJson (spell ty)),("edit",toJson (r.editInputs.contains name))] ++
      Json.opt "local" (r.forBody.named[name]?.map spell)
    (name,reportOpening row r.inputOpenings[name]?)
  Json.mkObj <| Json.opt "default" (r.defaultType.map spell) ++ [("named",Json.mkObj named)]

/-- A default can mix fixed code reads with caller-supplied terms.
    Resolve each literal read in the same catalog used during expansion. -/
private def defaultConstants (f : Frame.DeclarationFamily) (b : Source.HeaderBindings) : List (String × Json) := Id.run do
  let mut items := []
  for i in [:f.parameters.size] do
    let some text := f.parameters[i]!.default? | continue
    unless text.contains ':' || text.contains '.' do continue
    let .ok ts := lex f.file text f.firstLine | continue
    let earlier := f.parameters.extract 0 i
    let codes := b.books f.file
    for j in [:ts.size] do
      if j > 0 && [".",":"].contains ts[j-1]!.text then continue
      let first := ts[j]!
      if earlier.any (·.key == first.text) then continue
      let extra ← match Frame.Codes.codeAt? first.text ts j codes with
        | some label => pure label.extra
        | none =>
          let (name,n) := Frame.Logical.signatureAt ts j
          unless name.text.endsWith ".len" do continue
          pure n
      let term := ts.extract j (j+1+extra)
      let .ok value := Frame.StaticWord.named (.pure (.ok codes)) f.file term first.toSite | continue
      items := (String.join (term.toList.map (·.text)),integerJson value.number) :: items
  return items

/-- Let ordinary header substitution select whole signatures and input
    splices. Each selected name stands for a group marker during review. -/
private def headerGroups (path : String) (ts : Array Token) (issuer : Frame.IssuedSignatures) : Array Token := Id.run do
  let .ok h := Frame.Logical.prepareHeader path ts | return #[]
  let .ok header := Frame.Logical.substitute path h.tokens {} {issuer? := some issuer} "" | return #[]
  let mut names := #[]
  for i in [:header.size] do
    if header[i]!.text == "<captured>" then names := names.push header[i+1]!
  return names

private def fixedName (args : Std.HashMap String (Option String)) (name : String) :=
  let root := name.takeWhile (· != '.')
  (args.getD root (some root)).map (· ++ name.drop root.length)

private def signatureReads (f : Frame.DeclarationFamily) (b : Source.HeaderBindings) :
    Array Frame.DeclarationFamily := Id.run do
  let some scope := b.inputs? | return #[]
  if f.signature?.isSome || (scope.imports.definitions.getD f.file {}).isEmpty then return #[]
  let mut reads := #[]
  let mut local_ : Std.HashMap String (Option String) := {}
  for p in f.parameters do
    local_ := local_.insert p.key (p.default?.bind (fixedName local_))
  let identity := Std.HashMap.ofList (f.names.toList.map fun n => (n,n))
  let rows := f.body.mapIdx fun i s => if s.contains '{' then (f.row i identity).text else s
  let mut stop := 0
  for row in Source.Rows.all ("\n".intercalate rows.toList) do
    if row.number ≤ stop then continue
    let .ok (ts,last) := Source.Rows.tokens f.file row | continue
    stop := last.number
    for i in [:ts.size] do
      let head := ts[i]!
      unless ["fn","proc","signature"].contains head.text do continue
      let tail := ts.extract (i+1) ts.size
      let closure := head.text == "fn" && tail[0]?.any (fun n => ["(",":"].contains n.text)
      let pre := if closure then #[head,head.toSite.token "_"] else #[head]
      let find? := fun n => (fixedName local_ n).bind (scope.before f.definitionId)
      let issuer : Frame.IssuedSignatures := ⟨fun _ _ => some f.definitionId, fun _ n => do
        guard ((find? n.text).isSome || local_.contains (n.text.takeWhile (· != '.')))
        return {tokens := Frame.Logical.captured n}⟩
      for t in headerGroups f.file (pre ++ tail) issuer do
        if let some d := find? t.text then reads := reads.push d
      if head.text == "signature" then local_ := local_.insert tail[0]!.text none
  return reads

/-- Both file and package views use the defining header reader. The package
    contract keeps canonical identities. File queries display lexical names. -/
def templateFacts (files : Source.Files) (selected : Source.Symbols)
    (display? : Option Frame.TypeNames := none) : Except String (Json × List String) := do
  if selected.isEmpty then return (Json.mkObj [],[])
  let spell := display?.elim id (·.resolve)
  let wanted := Std.HashSet.ofList selected.values
  let mut facts : Std.HashMap String Json := {}
  let mut types := []
  for (file,names) in files.names do
    let defs := files.families.getD file {}
    let groups := (files.frameImports.getD file {}).ownInputs
    for (name,symbol) in names.own.templates do
      unless wanted.contains symbol do continue
      let some f := defs[name]? <|> groups[name]? | continue
      let captures := templateCaptures f names.nominals
      let schema ← templateSchema f (display?.getD {}) (captures := captures)
      types := schema.types ++ captures.values ++ types
      let mut row := schema.data.setObjVal! "arithmetic" (toJson f.arithmetic.text)
      if display?.isNone then row := row.setObjVal! "name" (toJson symbol)
      if f.assembly || display?.isNone then row := row.setObjVal! "assembly" (toJson f.assembly)
      let bindings := (files.readerInputs?.map (·.bindings file)).get!
      let mut signatures := #[]
      for d in signatureReads f bindings do
        let contract ← templateSchema d (display?.getD {})
        types := contract.types ++ types
        signatures := signatures.push contract.data
      unless signatures.isEmpty do row := row.setObjVal! "signatures" (.arr signatures)
      let constants := defaultConstants f bindings
      unless constants.isEmpty do row := row.setObjVal! "constants" (Json.mkObj constants)
      unless f.roles.isEmpty do
        let roles ← bindings.enter (.family f.arithmetic f.definitionId f.roles) {}
        row := row.setObjVal! "roles" (roleFacts roles spell)
        types := roles.defaultType.toList ++ roles.named.values ++ types
      facts := facts.insert symbol row
  let rows := selected.toList.filterMap fun (name,id) => facts[id]?.map (name,·)
  return (Json.mkObj rows,typeRoots types)

end Vive.Surface.Driver
