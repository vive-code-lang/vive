-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Ownership.Termination

open Vive.Compiler.Correspondence
open ViveProofs.Expressions.Resources (Text)
open ViveProofs.Ownership.Termination

run_cmd do
  let tests := "../../surface/tests/"
  let host := "host-ordering/algorithm/"
  let bounded := "iteration/readonly-count-helpers/candidate/application.vive"
  for (file,lib,name) in [
      (host ++ "source.vive",tests ++ host ++ "provider.vive","run"),
      ("records/field-scopes/source.vive","../../core/std/owned_vector.vive","keep"),
      (bounded,"../../core/std/vector_transfer.vive","prefix")] do
    let snap ← ViveProofs.Supplied.Snapshot.load (tests ++ file) lib
    let src ← IO.ofExcept ((Text.client (.capture snap)).read name)
    let _ ← IO.ofExcept (intrinsic src name)
    let _ ← IO.ofExcept (check src name)
    let some q := src.suppliers.procs.head? | throwError "missing provider"
    if (acyclic (supplied src.suppliers) (q.withCode #[.jump 0])).isOk then
      throwError "accepted an infinite provider loop"
  -- A successful provider pop shortens the collection restored by the client.
  let reader := tests ++ "resources/resident-word-count/candidate/source.vive"
  let snap ← ViveProofs.Supplied.Snapshot.load reader "../../core/std/vector_transfer.vive"
  let src ← IO.ofExcept ((Text.client (.capture snap)).read "run")
  let _ ← IO.ofExcept (check src "run")
  let some q := src.suppliers.procs.find? (fun p => (pop? src.suppliers p).isSome) | throwError "missing pop"
  if (pop? src.suppliers (q.withCode #[.step (.take 0 1) 1 1,.ret true])).isSome then
    throwError "accepted a positive reply after a refused take"
  -- The deque receives the updated record through a forwarded helper.
  let deque := tests ++ "stdlib/deque-get/candidate/application.vive"
  let bundle ← ViveProofs.Supplied.Snapshot.load deque "../../core/std/owned_deque.vive"
  let body ← IO.ofExcept ((Text.client (.capture bundle)).read "run")
  let _ ← IO.ofExcept (client body "run")
  let lower := fun q => boxed? (extract (g := body.suppliers)) q 0 3
  let some method := body.suppliers.procs.find? (fun p => (lower p).isSome) | throwError "missing deque take"
  let changed := method.withCode (method.code.map fun ins =>
    match ins with | .step (.stake ..) y _ => .jump y | op => op)
  if (lower changed).isSome then throwError "accepted a deque pop with every cell retained"
  -- Append relies on the representation of both vector inputs.
  let file := tests ++ "collections/retained-forwarders/alias/entry.vive"
  let input ← ViveProofs.Supplied.Snapshot.load file "../../core/std/vector_transfer.vive"
  let model ← IO.ofExcept ((Text.client (.capture input)).read "bag.append")
  let auth ← IO.ofExcept (Models.check model "bag.append")
  unless decide (auth.inputs = Models.Append.roles) do throwError "wrong input requirements for append"
  let some raw := model.suppliers.findProc? ":provider:vector_append<word>" | throwError "missing vector append"
  let skipped := raw.withCode (raw.code.set! 2 (.jump 3))
  if (Models.Append.check model.suppliers skipped).isSome then throwError "allowed transfer without reservation"
  -- Re-entering the same source phase with identical bindings has no descent.
  let cyclic : Marked.Protocol := .enter ⟨[.literal 1],[]⟩ fun _ => .again [⟨0,.input 0⟩]
  let loop := {src.program with source := fun _ => none,operations := fun _ => some cyclic}
  if (Lexical.Owned.Exact.Termination.intrinsic loop [] "run").isOk then
    throwError "accepted an infinite lexical loop"
