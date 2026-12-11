-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Load
import Vive.Surface.Provider.Json
import Vive.Surface.Provider

open Vive.Surface
open Vive.Core.Requirements
open Lean

private def require (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

private def containsText (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

private def rawProcedure (wire : Json) (name : String) : IO Json := do
  let rows : List Json <- IO.ofExcept (wire.getObjValAs? (List Json) "procedures")
  let some row := rows.find? (fun row => (row.getObjValAs? String "name").toOption == some name)
    | throw (IO.userError s!"missing real procedure {name}")
  return row

private def withRequirements (wire : Json) (rows : List Json) : IO Provider.Catalog := do
  let procedures : List Json <- IO.ofExcept (wire.getObjValAs? (List Json) "procedures")
  let procedures := procedures.map fun row =>
    if (row.getObjValAs? String "name").toOption == some "map_insert" then
      row.setObjVal! "requirements" (.arr rows.toArray)
    else row
  IO.ofExcept (Provider.Catalog.ofJson (wire.setObjVal! "procedures" (.arr procedures.toArray)))

private def refuse (catalog : Provider.Catalog) (types : Array Vive.Core.Ty) (needle : String) : IO Unit := do
  match catalog.select "map_insert" types with
  | .ok _ => throw (IO.userError s!"excluded selection admitted: {needle}")
  | .error why => require (containsText why needle) s!"wrong refusal: {why}"

private def propertyGoals (p : Provider.Procedure) := p.requirements.map (fun use => use.goal)

private def checkBase (catalog : Provider.Catalog) : IO Provider.Procedure := do
  let original <- IO.ofExcept (catalog.findProcedure "map_insert")
  require (original.params == ["K","V"] && original.keyParams == ["K"])
    "real map insertion family changed"
  require (propertyGoals original == [.property .key (.var "K"),
    .property .dispose (.var "V"),.property .dispose (.var "K")])
    "real map insertion requirements were lost or changed"
  let (target,selected) <- IO.ofExcept (catalog.select "map_insert" #[.word,.word])
  require (target == "map_insert<word,word>" && selected.params.isEmpty &&
    selected.keyParams.isEmpty && selected.requirements.isEmpty)
    "word properties did not discharge through Core checks"
  let drop <- IO.ofExcept (catalog.findProcedure "map_drop")
  require (propertyGoals drop == [.property .dispose (.var "K"),.property .dispose (.var "V")])
    "unconstrained map disposal metadata was lost"
  let (_,closedDrop) <- IO.ofExcept (catalog.select "map_drop" #[.word,.word])
  require closedDrop.requirements.isEmpty "ordinary word disposal was not discharged"
  let again <- IO.ofExcept (catalog.findProcedure "map_insert")
  require (again.requirements == original.requirements && again.keyParams == original.keyParams)
    "selection mutated the input catalog"
  return original

def main (args : List String) : IO UInt32 := do
  let [providerFile,snapshotFile] := args
    | throw (IO.userError "usage: WordPropertyTransport.lean CHECKED_CORE_PROVIDER INTERFACE_JSON")
  let direct <- Provider.Catalog.load (System.FilePath.mk providerFile)
  let amended (p : Provider.Procedure) := {direct with procedures := direct.procedures.insert p.name (.checked p)}
  let wire <- IO.ofExcept (Json.parse (<- IO.FS.readFile (System.FilePath.mk snapshotFile)))
  let decoded <- IO.ofExcept (Provider.Catalog.ofJson wire)
  let original <- checkBase direct
  discard <| checkBase decoded
  for name in ["ByteQuery_digest","map_merge_values"] do
    let checked ← IO.ofExcept (direct.findProcedure name)
    let saved ← IO.ofExcept (decoded.findProcedure name)
    require (toJson checked == toJson saved) s!"saved method lost public binding metadata: {name}"
  let decodedDrop <- IO.ofExcept (decoded.findProcedure "map_drop")
  require (decodedDrop.requirements.all fun use =>
    use.location == "" && use.origin == .direct "checked projection")
    "legacy wire explanations invented exact source provenance"
  let raw <- rawProcedure wire "map_insert"
  let rows : List Json <- IO.ofExcept (raw.getObjValAs? (List Json) "requirements")
  let reports := [
    "{\"kind\":\"selectedCall\",\"procedure\":\"map_insert\",\"types\":[{\"kind\":\"parameter\",\"name\":\"K\"},{\"kind\":\"parameter\",\"name\":\"V\"}],\"operation\":\"call 'hm_write'\",\"location\":\"authority.vive:12\"}",
    "{\"kind\":\"binding\",\"method\":\"map_insert\",\"types\":[{\"kind\":\"parameter\",\"name\":\"K\"},{\"kind\":\"parameter\",\"name\":\"V\"}],\"operation\":\"ref.hash\",\"location\":\"authority.vive:13\"}",
    "{\"kind\":\"dispose\",\"type\":{\"kind\":\"parameter\",\"name\":\"V\"},\"ifFault\":{\"procedure\":\"map_insert\",\"types\":[{\"kind\":\"parameter\",\"name\":\"K\"},{\"kind\":\"parameter\",\"name\":\"V\"}]},\"operation\":\"call 'hm_write'\",\"location\":\"authority.vive:14\"}",
    "{\"kind\":\"key\",\"type\":{\"kind\":\"nominal\",\"name\":\"HashMap\",\"arguments\":[{\"kind\":\"parameter\",\"name\":\"K\"},{\"kind\":\"parameter\",\"name\":\"V\"}]},\"operation\":\"ref.hash\",\"location\":\"authority.vive:15\"}"]
  let application : Vive.Core.ProcInstance := .mk "map_insert" [.var "K",.var "V"]
  let retained : List Use := [
    .mk (.binding application.name application.types) "authority.vive:12" (.call "hm_write") (some application),
    .mk (.binding application.name application.types) "authority.vive:13" (.direct "ref.hash") none,
    .mk (.disposeOnFault application (.var "V")) "authority.vive:14" (.call "hm_write") none,
    .mk (.property .key (.named "HashMap" [.var "K",.var "V"])) "authority.vive:15" (.direct "ref.hash") none]
  for text in reports, expected in retained do
    let row <- IO.ofExcept (Json.parse text)
    let wireCatalog <- withRequirements wire (rows ++ [row])
    let wireOriginal <- IO.ofExcept (wireCatalog.findProcedure "map_insert")
    let (_,wireSelected) <- IO.ofExcept (wireCatalog.select "map_insert" #[.word,.word])
    require (wireSelected.requirements == [expected] && wireOriginal.requirements.length == 4)
      "wire route lost a conditional/method/fault/nominal obligation or explanation"
    -- Negative-only restrictions on a genuine checked frame, never a fake happy provider.
    let altered := {original with requirements := original.requirements ++ [expected]}
    let directCatalog := amended altered
    let (_,directSelected) <- IO.ofExcept (directCatalog.select "map_insert" #[.word,.word])
    require (directSelected.requirements == [expected]) "direct residual authority changed"
  refuse direct #[.ref .word,.word] "supply exactly its explicit Core word type arguments"
  let unknown := {original with keyParams := ["Missing"]}
  refuse (amended unknown) #[.word,.word]
    "key bound names an unknown type parameter"
  let ordered := {original with orderParams := ["K"]}
  refuse (amended ordered) #[.word,.word]
    "constrained Core families require a separate binding"
  let floating := {original with floatParam? := some "K"}
  refuse (amended floating) #[.word,.word]
    "constrained Core families require a separate binding"
  -- Malformed procedure rows are recorded lazily, not rejected as a whole catalog.
  let malformed <- IO.ofExcept (Json.parse "{\"kind\":\"mysteryAuthority\",\"type\":{\"kind\":\"parameter\",\"name\":\"K\"}}")
  let broken <- withRequirements wire [malformed]
  discard <| IO.ofExcept (broken.findProcedure "map_len")
  refuse broken #[.word,.word] "unsupported checked Core requirement kind"
  IO.println "PASS direct and wire word property checks; residual authority and explanations remain fenced"
  return 0
