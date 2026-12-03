-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Plan

/-! Infer candidate control coordinates and facts from the labels
    of the two actual C functions. The identifiers guide discovery.
    Validation of the operations and every edge justifies a match. -/
namespace Vive.C.Scalar.Motion

private def ordinary (cold : Worker) (pc : String) : String := Id.run do
  if let [_,id] := pc.splitOn "_motion_first_" then return "L" ++ id
  if let [_,id] := pc.splitOn "_motion_lap_" then return "L" ++ id
  if (cold.fetch pc).isSome then return pc
  return Peeling.originalLabel pc

def coordinate (hot cold : Worker) (pc : String) :=
  match hot.fetch pc with
  | none => ""
  | some (.transfer f) =>
    if pc.endsWith "_motion_init" || pc.endsWith "_motion_advance" then ordinary cold f.next else ordinary cold pc
  | _ => ordinary cold pc

private def initializers (w : Worker) : List (String × List Memo) :=
  w.blocks.filterMap fun (pc,b) => do
    let [stem,"init"] := pc.splitOn "_motion_" | none
    let .transfer f := b | none
    return (stem,f.body.filterMap Memo.read)

private def recorded (w : Worker) (regions : List (String × List Memo)) : Requests Memo := Id.run do
  let mut states : Requests Memo := {}
  let mut marks : Requests Memo := {}
  for (stem,ms) in regions do states := states.insert stem ms
  for (pc,b) in w.blocks do
    let [stem,phase] := pc.splitOn "_motion_" | continue
    if !(phase.startsWith "lap_" || phase == "advance") then continue
    let prev := states.getD stem []
    marks := marks.insert pc prev
    if let .transfer ⟨_,[act],_⟩ := b then
      if (amount? act).isSome then
        let next := prev.map fun m => (rebase? w.address b m).getD m
        states := states.insert stem next
  return marks

def propose (h c : Worker) : Plan :=
  let regions := initializers h
  let all := regions.flatMap Prod.snd
  let keys := all.map Memo.key
  let seeds := regions.map fun (stem,ms) =>
    (stem ++ "_motion_init", ((ms.flatMap (sources ·.expr)).filter (!keys.contains ·)).eraseDups)
  let inputs := requirements h (produces h) seeds
  let saved := recorded h regions
  let copies := copyRequests h all
  ⟨keys,fun pc => ⟨inputs.getD pc [],saved.getD pc [] ++ copies.getD pc []⟩,coordinate h c⟩

end Vive.C.Scalar.Motion
