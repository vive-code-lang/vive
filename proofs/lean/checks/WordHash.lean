-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import Vive.Compiler.Coverage.Libraries.WordHash
import ViveProofs.Libraries.Authored.Certificate
import ViveProofs.Libraries.Authored.Catalog.Hash

open ViveProofs.Libraries.Authored
open Vive.Compiler.Coverage.Libraries (firstCall? wordHash?)

private abbrev Profile := String × Vive.Core.Ty × Vive.Core.Ty

run_cmd
  let scalarProfiles := Catalog.hash none
  for file in ["owned_map_storage","owned_map_core","owned_hash_map","map","owned_hash_set","packed_bytes","byte_pool","byte_index"] do
    let lib ← IO.ofExcept (discover (← Vive.Source.load ("../../core/std/" ++ file ++ ".vive")))
    let hash := Catalog.hash (some lib.checked)
    let values : List Profile :=
      [("word",.word,.word),("owner",.owner,.owner)]
    let profiles : List Profile := match file with
      | "packed_bytes" => [("byte view",.word,.word)]
      | "owned_hash_map" | "map" | "owned_hash_set" | "byte_pool" | "byte_index" => values
      | _ => values ++ [("word-owner",.word,.owner),("owner-word",.owner,.word)]
    for (profile,key,value) in profiles do
      let rows := (requests lib).map fun q =>
        {q with types := q.types.mapIdx fun i _ => if i=0 then key else value}
      let methods := rows.filter fun q => (chooseRule scalarProfiles q).isSome
      if methods.isEmpty then throwError "no {profile} contracts for {file}"
      for ans in batch lib methods do
        let name := ans.1.proc.sourceName
        unless (assess hash ans).verified do throwError "cannot certify {profile} worker {name}"
        let s ← IO.ofExcept ans.2
        let caller ← IO.ofExcept (s.graph.procedure (ans.1.physical s.scope.program))
        let report := if ans.1.direct then wordHash? s.graph caller caller name []
          else firstCall? s.graph caller s.names (wordHash? s.graph caller)
        unless report.isSome do throwError "cannot certify {profile} entry for {name}"
      IO.println s!"{file}: {methods.length} {profile} worker contracts and selected entries"
