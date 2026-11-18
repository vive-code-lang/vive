-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import Vive.Surface.Provider.Load

open Vive.Surface

private def require (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def containsText (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

/-- The only authority input is the ordinary checked Core provider loader.
    Frontend retains its access-adjusted Catalog, so no reconstruction or
    fabricated saved declaration projection is needed for the second route. -/
private def admit (file : System.FilePath) (provider : Provider.Catalog) : IO Frontend := do
  let graph <- ModuleGraph.load file
  let admitted <- IO.ofExcept (Frontend.admit graph (some provider))
  require admitted.provider.isSome "Frontend lost the checked provider Catalog"
  require (admitted.linked.units.size == 1) "expected the exact standalone packet actor"
  require admitted.failureScopes.marked "expected actual admitted using scopes"
  require (!admitted.failureScopes.moduleScope && !admitted.failureScopes.usesCount &&
    !admitted.failureScopes.loopScope) "actor escaped the bounded standalone scope profile"
  require (!admitted.ownership.isEmpty) "actor did not enter resource ownership checking"
  return admitted

/-- Same linked units, provider and public declarations as the successful
    Frontend admission. Deliberately omit all optional route metadata.
    This matches the normal standalone contextual type mode; these actors have
    no special owner-limit or single-owner overrides. -/
private def defaultRoute (admitted : Frontend) : Except String Pipeline :=
  Pipeline.checkUnits admitted.linked.units {contextualPositions := true}
    admitted.provider admitted.linked.publicDeclarations

private def shapeCase (packet : System.FilePath) (provider : Provider.Catalog)
    (shape diagnosticShape : String) : IO Unit := do
  let control <- admit (packet / s!"{shape}-control.vive") provider
  match defaultRoute control with
  | .ok _ => pure ()
  | .error why => throw (IO.userError s!"{shape} ordinary control refused on default route: {why}")
  let candidate <- admit (packet / s!"{shape}-candidate.vive") provider
  match defaultRoute candidate with
  | .ok _ => throw (IO.userError s!"{shape} compound policy site admitted with default route metadata")
  | .error why =>
    require (containsText why "S_UNSUPPORTED" && containsText why
      s!"{diagnosticShape} match sites require ordinary policy-free local owners")
      s!"{shape} default route refused for an unexpected reason: {why}"
  IO.println s!"PASS {shape}: Frontend candidate admits; identical default-route candidate refuses at compound policy fence; ordinary control admits on both routes"

def main (args : List String) : IO UInt32 := do
  let [packet,providerFile] := args
    | throw (IO.userError "usage: RawRoute.lean PACKET_DIRECTORY CHECKED_CORE_PROVIDER.vive")
  let provider <- Provider.Catalog.load (System.FilePath.mk providerFile)
  shapeCase (System.FilePath.mk packet) provider "record" "record"
  shapeCase (System.FilePath.mk packet) provider "named" "outcome"
  IO.println "PASS raw-route boundary: two exact Source pairs; no Profile constructed or supplied"
  return 0
