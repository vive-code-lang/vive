-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import Vive.Compiler.Coverage.Libraries.WordHash
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.Hash

open ViveProofs.Libraries.Authored

run_cmd
  for file in ["owned_map_storage","owned_map_core","owned_hash_set"] do
    let lib ← IO.ofExcept (discover (← Vive.Source.load ("../../core/std/" ++ file ++ ".vive")))
    let words := (requests lib).map fun q => {q with types := q.types.map fun _ => Vive.Core.Ty.word}
    let methods := words.filter fun q => (chooseRule Catalog.hash q).isSome
    if methods.isEmpty then throwError "no word contracts for {file}"
    for ans in batch lib methods do
      let name := ans.1.proc.sourceName
      unless (assess Catalog.hash ans).verified do throwError "cannot certify {name}"
      let s ← IO.ofExcept ans.2
      let caller ← IO.ofExcept (s.graph.procedure (ans.1.physical s.scope.program))
      unless (Vive.Compiler.Coverage.Libraries.wordHash? s.graph caller s.names).isSome do
        throwError "cannot certify a call to {name}"
    IO.println s!"{file}: {methods.length} word contracts and their callers"
