-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog

open Vive.Core ViveProofs.Libraries Authored

run_cmd
  for path in ["heap_storage","binary_heap"] do
    let lib ← IO.ofExcept (discover (← Vive.Source.load ("../../core/std/"++path++".vive")))
    let examples := (requests lib).flatMap fun e =>
      [Ty.word,Ty.owner].map fun key => {e with types:=e.types.map (fun _ => key)}
    for ans in batch lib examples do
      unless (assess lib.rules ans).verified do
        throwError "unable to certify {ans.1.proc.sourceName} at {reprStr ans.1.types}"
    IO.println s!"{path} checked {examples.length} instances"
