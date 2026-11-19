-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import Vive.Surface.Provider.Load

open Vive.Surface

private def containsText (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

def main (args : List String) : IO UInt32 := do
  let [packet,providerFile] := args
    | throw (IO.userError "usage: RawCaps.lean PACKET_DIRECTORY CHECKED_CORE_PROVIDER.vive")
  let provider <- Provider.Catalog.load (System.FilePath.mk providerFile)
  for treatment in ["control", "candidate"] do
    let graph <- ModuleGraph.load (System.FilePath.mk packet / treatment / "entry.vive")
    let admitted <- IO.ofExcept (Frontend.admit graph (some provider))
    -- A restrictive explicit ordinary limit is never raised by the new
    -- count-only metadata. Use the actual linked units/provider/public names.
    match Pipeline.checkUnits admitted.linked.units {contextualPositions := true}
        admitted.provider admitted.linked.publicDeclarations {} 1 with
    | .ok _ => throw (IO.userError s!"{treatment}: explicit global one-owner limit was bypassed")
    | .error why => do
      unless containsText why "S_RESOURCE" &&
          containsText why "at most 1 simultaneous Source owners are admitted" do
        throw (IO.userError s!"{treatment}: unexpected raw cap refusal: {why}")
  -- Resolve the real counted fence beside its exact defining bag copy.
  let base := System.FilePath.mk packet
  let countedGraph <- ModuleGraph.load (base / "fences" / "count-two-owner-candidate.vive")
  let linked <- IO.ofExcept (linkGraph countedGraph true)
  let some rootName := linked.origins.toList.findSome? (fun (name,origin) =>
      if origin.moduleName == countedGraph.root && origin.name == "run" then some name else none)
    | throw (IO.userError "missing genuine counted fence root origin")
  let facts := Profiles.Graph.ofModules linked.units
  unless facts.units.any (fun u => u.functions.any (fun f =>
      f.decl.name.text == rootName && f.facts.count.isSome)) do
    throw (IO.userError "raw minimum fence lost its actual count body")
  -- Re-elaborate and recheck real units and catalog with C greater than G.
  -- The optional count restriction must never raise the explicit global cap.
  match Pipeline.checkUnits linked.units {contextualPositions := true}
      (some provider) linked.publicDeclarations {} 1 {} {} (some 4) with
  | .ok _ => throw (IO.userError "count cap four raised explicit global cap one")
  | .error why => do
    unless containsText why "S_RESOURCE" &&
        containsText why "at most 1 simultaneous Source owners are admitted" do
      throw (IO.userError s!"counted minimum fence: unexpected refusal: {why}")
  IO.println "PASS genuine counted body applies minimum of global one and count four"
  IO.println "PASS genuine Frontend graphs retain explicit raw Pipeline owner limit one"
  return 0
