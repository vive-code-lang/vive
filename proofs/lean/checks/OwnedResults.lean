-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Ownership.Results.HostInputs

open Vive.Compiler.Correspondence
open ViveProofs.Expressions.Resources (Text)
open Lexical.Owned.Results (Assumption Contract Format Kind only inspect)

run_cmd do
  let vector := "../../core/std/owned_vector.vive"
  let tests := "../../surface/tests/"
  let fields := "host-fields/"
  let capture := "modules/composition/"
  let host := "host-ordering/algorithm/"
  let repeated := "temporary-words/slot-budget/peer/"
  let nested := "records/owned-wrappers/"
  let examples : List (String × String × String × Bool) := [
    ("collections/counted/candidate.vive",vector,"run",true),
    (fields ++ "informed/leaf.vive",tests ++ fields ++ "captures/provider.vive","ready",true),
    (fields ++ "text/accessor.vive",tests ++ fields ++ "text/provider.vive","different",true),
    (capture ++ "capture.vive",tests ++ capture ++ "host-provider.vive","select",true),
    (repeated ++ "retained-16.vive",tests ++ repeated ++ "provider.vive","run",true),
    (host ++ "source.vive",tests ++ host ++ "provider.vive","run",true),
    (nested ++ "call-returns/source.vive",vector,"wrap",false),
    (nested ++ "result-candidate/source.vive",vector,"make",false),
    (nested ++ "factories/source.vive",vector,"forward",false),
    ("resources/resident-record-returns/candidate/application.vive","../../core/std/vector_transfer.vive","run",true)]
  for (path,lib,name,copy) in examples do
    let snapshot ← ViveProofs.Supplied.Snapshot.load (tests ++ path) lib
    let input := Text.client (.capture snapshot)
    let read ← IO.ofExcept (ViveProofs.Ownership.Results.reader input)
    let proof ← IO.ofExcept (read.check name)
    let src := proof.selected.proof.src
    if src.fn.decl.name.text != name then throwError "read the wrong declaration"
    unless Marked.physical src.types src.fn.result == !copy do throwError "wrong stored layout"
    if path.startsWith nested || path.startsWith "resources/" || name == "ready" || name == "select" then
      let meaning := input.read name
      let compiled := input.prepare.map Prod.fst
      let worker ← IO.ofExcept (ViveProofs.Expressions.Resources.check meaning compiled name name)
      let issued ← IO.ofExcept (ViveProofs.Ownership.Results.endorse proof worker)
      unless issued.needs == (name == "forward" || name == "ready") do throwError "wrong stored input requirements"
      if name == "ready" then
        let _ ← IO.ofExcept (ViveProofs.Ownership.Results.endorseHost proof worker)
        pure ()
    if path.startsWith "collections/" then
      unless proof.selected.mode == Assumption.arbitrary && !proof.selected.proof.typed do
        throwError "lost the unconditional loop result"
      let start := proof.selected.proof.header.frame.ports.tag
      let invalid : Contract := ⟨[],fun ok => if ok then [Format.only (.slot start) (Kind.word (.fixed 17))] else []⟩
      if (inspect read.program (only name invalid) name).isOk then throwError "accepted an undeclared return tag"
