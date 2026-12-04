-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Package.Load
import ViveProofs.Expressions.PublicDomains

open Vive.Core
open ViveProofs.Expressions

private def checkResult (src : Resources.Text) (name : String) (mode : PublicDomains.Reader)
    (args : List HostInput) (want : List UInt64) : IO Unit := do
  let input ← IO.ofExcept (src.prepare.map Prod.fst)
  let c ← IO.ofExcept (PublicDomains.check src (.ok input) name name)
  unless c.reader == mode && c.proof.view.encoding == .packet do throw (IO.userError "unexpected publication route")
  let (result,_) ← IO.ofExcept (runHostObserved input name args 100000 {})
  unless result.ok && result.outputs.map Prod.snd == want do throw (IO.userError "unexpected host packet")

run_cmd do
  let values ← Vive.Source.load "../../core/tests/integration/tooling/arithmetic.vive"
  checkResult (.file (.capture values)) "increment" .components [.word 3] [10]
  let dir := "../../surface/tests/host-fields/"
  let host ← ViveProofs.Supplied.Snapshot.load (dir ++ "informed/leaf.vive") (dir ++ "captures/provider.vive")
  for (b,w) in [(false,0),(true,1)] do
    checkResult (.client (.capture host)) "ready" .resource [.record "Row" [.word 5,.boolean b]] [w]

open Vive Vive.Compiler in
run_cmd do
  let mod := "task_projection"
  let spec : Surface.Package.ModuleSpec := {name := mod,«interface» := some "api.vive",surface := some ["policy.vive"]}
  let req : Package.SourceRequest := {
    identity := mod ++ "@1", directory := "../../surface/tests/package-interop/task-projection",
    sources := [], logicalModules := some [spec] }
  let original ← Packages.Text.load req
  let admitted ← Package.admitSources req [] []
  let units := [admitted.product.image]
  let name := original.key mod "choose"
  let c ← IO.ofExcept (PublicDomains.package original units name)
  unless c.proof.view.encoding matches .split _ do throwError "lost the split exit layout"
  let graph ← IO.ofExcept (Package.link units)
  let (result,_) ← IO.ofExcept (runHostObserved graph name [.word 17] 1000 {})
  unless result.ok && result.outputs == [("v",17)] do throwError "incorrect split value or field"
  discard <| IO.ofExcept (PublicDomains.package original units (original.key mod "run"))
