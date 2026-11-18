-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import Vive.Surface.Provider.Load

open Vive.Surface

private def require (ok : Bool) (message : String) : IO Unit := do
  unless ok do throw (IO.userError message)

private def containsText (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

private def fence (result : Except String Frontend) (label : String) : IO Unit := do
  match result with
  | .ok _ => throw (IO.userError s!"{label}: compound policy site unexpectedly admitted")
  | .error why => do
    require (containsText why "S_UNSUPPORTED" && containsText why
      "record match sites require ordinary policy-free local owners")
      s!"{label}: unexpected refusal: {why}"

private def defaultRoute (admitted : Frontend) : Except String Pipeline :=
  Pipeline.checkUnits admitted.linked.units {contextualPositions := true}
    admitted.provider admitted.linked.publicDeclarations

private def replaceExactly (text old replacement : String) (count : Nat) : IO String := do
  require ((text.splitOn old).length == count + 1) s!"overlay anchor drift: {old}"
  return text.replace old replacement

/-- The only edits are explicit, checked-count overlays of the four packet files.
    Both treatments acquire outside the count, under the already admitted
    two-marker/all-marked profile. No disk writes or Profile construction. -/
private def counted (text : String) : IO String := do
  let text <- replaceExactly text "  using keep b := open_b();\n"
    "  using keep b := open_b();\n  for i in 0..flow {}\n" 2
  replaceExactly text "  using replace b := open_b();\n"
    "  using replace b := open_b();\n  for i in 0..flow {}\n" 2

/-- Existing normal while scopes admit one marked owner per function.
    Remove B and its explicit close before adding the empty while. -/
private def looped (text : String) : IO String := do
  let text <- replaceExactly text "  using keep b := open_b();\n" "" 2
  let text <- replaceExactly text "  using replace b := open_b();\n" "" 2
  let text <- replaceExactly text "  closed_b := finish(b)?;\n" "" 4
  let text <- replaceExactly text "  using keep a := open_a();\n"
    "  using keep a := open_a();\n  while false {}\n" 2
  replaceExactly text "  using replace a := open_a();\n"
    "  using replace a := open_a();\n  while false {}\n" 2

private def overlayCase (packet : System.FilePath) (provider : Provider.Catalog)
    (name : String) (edit : String -> IO String) (isCount : Bool) : IO Unit := do
  let controlFile := packet / "control" / "worker.vive"
  let controlText <- edit (<- IO.FS.readFile controlFile)
  let controlGraph <- ModuleGraph.load controlFile (some controlText)
  let control <- IO.ofExcept (Frontend.admit controlGraph (some provider))
  require (control.failureScopes.marked && !control.failureScopes.moduleScope &&
    control.failureScopes.loopScope && control.failureScopes.usesCount == isCount)
    s!"{name}: ordinary control did not select the actual expected profile"
  let candidateFile := packet / "candidate" / "worker.vive"
  let candidateText <- edit (<- IO.FS.readFile candidateFile)
  let candidateGraph <- ModuleGraph.load candidateFile (some candidateText)
  fence (Frontend.admit candidateGraph (some provider)) name
  IO.println s!"PASS {name}: genuine standalone profile control admits; compound site remains refused"

def main (args : List String) : IO UInt32 := do
  let [packet,providerFile] := args
    | throw (IO.userError "usage: RawRoute.lean PACKET_DIRECTORY CHECKED_CORE_PROVIDER.vive")
  let packet := System.FilePath.mk packet
  let provider <- Provider.Catalog.load (System.FilePath.mk providerFile)
  let controlGraph <- ModuleGraph.load (packet / "control" / "entry.vive")
  let control <- IO.ofExcept (Frontend.admit controlGraph (some provider))
  require (controlGraph.modules.size == 2 && control.failureScopes.marked &&
    control.failureScopes.moduleScope && !control.failureScopes.usesCount &&
    !control.failureScopes.loopScope) "control did not enter the actual modular non-loop profile"
  match defaultRoute control with
  | .ok _ => pure ()
  | .error why => throw (IO.userError s!"modular ordinary control refused default route: {why}")
  let candidateGraph <- ModuleGraph.load (packet / "candidate" / "entry.vive")
  let candidate <- IO.ofExcept (Frontend.admit candidateGraph (some provider))
  require (candidateGraph.modules.size == 2 && candidate.failureScopes.marked &&
    candidate.failureScopes.moduleScope && !candidate.failureScopes.usesCount &&
    !candidate.failureScopes.loopScope && candidate.provider.isSome)
    "candidate did not retain the actual modular non-loop profile/provider"
  match defaultRoute candidate with
  | .ok _ => throw (IO.userError "modular compound candidate inherited route metadata by default")
  | .error why => do
    require (containsText why "S_UNSUPPORTED" && containsText why
      "record match sites require ordinary policy-free local owners")
      s!"unexpected default-route refusal: {why}"
  IO.println "PASS modular: real Frontend candidate admits; same linked units/provider/public declarations refuse default Pipeline metadata; ordinary control admits both"
  overlayCase packet provider "counted exclusion" counted true
  overlayCase packet provider "while exclusion" looped false
  IO.println "PASS modular route/exclusions: no Profile constructed or supplied; four disk Sources unchanged"
  return 0
