-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frontend
import Vive.Surface.Provider.Load

open Vive.Surface

private def containsText (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

private def refused (admitted : Frontend) (label message : String) : IO Unit := do
  match admitted.lowerLinked with
  | .ok _ => throw (IO.userError s!"{label}: altered resident-return authority lowered")
  | .error why => do
    unless containsText why "S_RESOURCE" && containsText why message do
      throw (IO.userError s!"{label}: unexpected refusal: {why}")

def main (args : List String) : IO UInt32 := do
  let [packet,providerFile] := args
    | throw (IO.userError "usage: RawCertificates.lean PACKET CHECKED_CORE_PROVIDER.vive")
  let graph <- ModuleGraph.load (System.FilePath.mk packet / "candidate" / "application.vive")
  let provider <- Provider.Catalog.load (System.FilePath.mk providerFile)
  let admitted <- IO.ofExcept (Frontend.admit graph (some provider))
  unless admitted.checked.functions.any (fun fn => !fn.residentReturns.isEmpty) do
    throw (IO.userError "genuine candidate has no resident-return certificate")
  discard <| IO.ofExcept admitted.lowerLinked
  let missing := {admitted with checked := {admitted.checked with
    functions := admitted.checked.functions.map (fun fn => {fn with residentReturns := {}})}}
  refused missing "missing" "resident return lacks its ownership certificate"
  let mismatched := {admitted with checked := {admitted.checked with
    functions := admitted.checked.functions.map (fun fn => {fn with
      residentReturns := fn.residentReturns.map (fun _ proof =>
        {proof with resident := {proof.resident with binder := Prod.mk 0 0}})})}}
  refused mismatched "mismatch" "resident return certificate differs from its lexical arm"
  IO.println "PASS genuine resident returns lower; missing and mismatched certificates refuse"
  return 0
