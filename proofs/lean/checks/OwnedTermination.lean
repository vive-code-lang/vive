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
  -- Re-entering the same source phase with identical bindings has no descent.
  let cyclic : Marked.Protocol := .enter ⟨[.literal 1],[]⟩ fun _ => .again [⟨0,.input 0⟩]
  let ok : Lexical.Owned.Exact.Termination.Names (fun _ => True) := fun _ => .ok ⟨True.intro⟩
  if (Lexical.Owned.Exact.Termination.worker Lexical.Owned.Exact.Termination.decideHeader ok cyclic).isOk then
    throwError "accepted an infinite lexical loop"
