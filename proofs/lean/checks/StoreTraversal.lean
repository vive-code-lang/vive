-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Traversal
import ViveProofs.Traversal.Stores

open Vive.Core Reference Interleaving
open ViveProofs.Traversal.Stores

run_cmd
  let files ← Vive.Source.load "../../surface/tests/concurrency/scopes/partition.vive"
  let cert ← IO.ofExcept (ViveProofs.Traversal.certify files "run")
  let graph := cert.1.selected.graph
  let some paint := graph.procs.find? (·.decl.sourceName == "paint") | throwError "missing paint"
  let headers := (List.range paint.code.size).filter (fun i => (find? paint i).isSome)
  unless cert.2.val.sum == 1 && headers.length == 1 do throwError "missing paint traversal"

  let q ← IO.ofExcept (graph.procedure "run")
  let cfg : Vive.Runtime.Service.RunOptions := {}
  let mem : Memory := {regions := #[⟨#[40,0,0,0,0,0,0,0,50]⟩]}
  let whole : ByteView := ⟨0,1,7⟩
  let args : Slots := #[some (.byteView whole),some (.word 2),some (.word 5),none,none]
  let (task,world) := boot q args mem
  let ticks := List.range 200
  let journals := [([true],expected ⟨0,1,2⟩ 1 0 2),
                   ([false,true],expected ⟨0,3,3⟩ 2 0 3),
                   ([false,false,true],expected ⟨0,6,2⟩ 3 0 2)]
  let windows := Windows.split (.part ⟨0,1,2⟩ 1 0 2) (.split (.part ⟨0,3,3⟩ 2 0 3) (.part ⟨0,6,2⟩ 3 0 2))
  for schedule in [ticks,ticks.map (fun _ => 0),ticks.reverse] do
    let some _ := windows.locate? graph cfg {} task world schedule | throwError "a paint worker missed its range"
    let seen := decode (tape graph cfg {} task world schedule)
    unless decide (seen.Perm windows.records) do throwError "wrong combined stores"
    let (.returned (.returned true _) ..,last) ← IO.ofExcept (Schedule.run graph cfg {} task world schedule)
      | throwError "scoped traversal did not return"
    unless last.memory.regions[0]!.data == #[40,1,1,2,2,2,3,3,50] do throwError "incorrect final store"
    for (path,writes) in journals do
      let seen := log graph cfg {} path task world schedule
      unless seen == writes do throwError "unexpected stores through {repr path}: {repr seen}"
