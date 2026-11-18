-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import Vive.Surface.Provider.Load

open Vive.Surface

private def require (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def containsText (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

private def get [Lean.FromJson a] (value : Lean.Json) (field : String) : IO a :=
  IO.ofExcept (value.getObjValAs? a field)

private def expectedFence (why code message label : String) : IO Unit :=
  require (containsText why code && containsText why message)
    s!"{label}: unexpected refusal: {why}"

private def defaultRoute (admitted : Frontend) : Except String Pipeline :=
  Pipeline.checkUnits admitted.linked.units {contextualPositions := true}
    admitted.provider admitted.linked.publicDeclarations

private def checkProfile (admitted : Frontend) (label : String) : IO Unit :=
  require (admitted.failureScopes.marked && admitted.failureScopes.usesCount &&
    admitted.failureScopes.loopScope && !admitted.failureScopes.moduleScope &&
    !admitted.failureScopes.singleCountOwner && admitted.provider.isSome)
    s!"{label}: did not retain the genuine standalone marked count profile/provider"

private def shapeCase (packet : System.FilePath) (provider : Provider.Catalog)
    (shape diagnosticShape : String) : IO Unit := do
  let controlGraph <- ModuleGraph.load (packet / s!"{shape}-control.vive")
  let control <- IO.ofExcept (Frontend.admit controlGraph (some provider))
  checkProfile control s!"{shape} control"
  match defaultRoute control with
  | .ok _ => pure ()
  | .error why => do
    throw (IO.userError s!"{shape} ordinary control refused default route: {why}")
  let candidateGraph <- ModuleGraph.load (packet / s!"{shape}-candidate.vive")
  let candidate <- IO.ofExcept (Frontend.admit candidateGraph (some provider))
  checkProfile candidate s!"{shape} candidate"
  match defaultRoute candidate with
  | .ok _ => throw (IO.userError s!"{shape}: count-body candidate inherited default route authority")
  | .error why => do
    expectedFence why "S_UNSUPPORTED"
      s!"{diagnosticShape} match sites require ordinary policy-free local owners" shape
  IO.println s!"PASS {shape}: genuine count-body Frontend admission; identical default-route units/provider/public names refuse; ordinary control admits both"

private def negativeCases (packet : System.FilePath) (provider : Provider.Catalog) : IO Unit := do
  let document <- IO.ofExcept (Lean.Json.parse (<- IO.FS.readFile (packet / "ROUTE-ADOPTION.json")))
  let anchors : Array Lean.Json <- get document "base_anchors"
  let rows : Array Lean.Json <- get document "rows"
  require (rows.size == 7) "negative recipe count drift"
  for row in rows do
    let id : String <- get row "id"
    let base : String <- get row "base"
    require (base == "record-control.vive") s!"{id}: unsupported negative base"
    let file := packet / base
    let text <- IO.FS.readFile file
    for anchor in anchors do
      let needle : String <- get anchor "text"
      let count : Nat <- get anchor "count"
      require ((text.splitOn needle).length == count + 1) s!"{id}: source anchor drift: {needle}"
    let controlAppend : String <- get row "control_append"
    let candidateAppend : String <- get row "candidate_append"
    let controlGraph <- ModuleGraph.load file (some (text ++ controlAppend))
    let control <- IO.ofExcept (Frontend.admit controlGraph (some provider))
    checkProfile control s!"{id} control"
    let candidateGraph <- ModuleGraph.load file (some (text ++ candidateAppend))
    match Frontend.admit candidateGraph (some provider) with
    | .ok _ => throw (IO.userError s!"{id}: excluded compound site admitted")
    | .error why => do
      let code : String <- get row "expected_code"
      let message : String <- get row "expected_message"
      expectedFence why code message id
    IO.println s!"PASS exclusion {id}: complete ordinary control admits; exact compound neighbor refuses"

def main (args : List String) : IO UInt32 := do
  let [packet,providerFile] := args
    | throw (IO.userError "usage: RawRoute.lean PACKET_DIRECTORY CHECKED_CORE_PROVIDER.vive")
  let packet := System.FilePath.mk packet
  let provider <- Provider.Catalog.load (System.FilePath.mk providerFile)
  shapeCase packet provider "record" "record"
  shapeCase packet provider "named" "outcome"
  negativeCases packet provider
  IO.println "PASS exact outer-count route: no Profile constructed or supplied; frozen Sources/CASES/FENCES unchanged"
  return 0
