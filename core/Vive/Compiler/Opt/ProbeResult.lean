-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall
import Vive.Compiler.Opt.ProbeCase

namespace Vive.Compiler.HostCall
open Core Lean Opt

private def differingIndex? [BEq α] (xs ys : Array α) : Option Nat := Id.run do
  for i in [:max xs.size ys.size] do
    if xs[i]? != ys[i]? then return some i
  return none

/-- Compare exits, then output pointers in declaration order, then writable
    regions in argument order. Slot names survive removal of other formals. -/
def firstDifference (abi : HostCall) (expected actual : Observation) : Option ProbeDifference := Id.run do
  if expected.ok != actual.ok then
    return some ⟨[toJson "status"],"status",toJson expected.status,toJson actual.status⟩
  if let some i := differingIndex? expected.words actual.words then
    let (field,kind) := if expected.ok then ("result","value") else ("refusal","clobbered")
    let name := (abi.outputs[i]?.map (toJson ·.name)).getD (toJson i)
    return some ⟨[toJson field,name],kind,toJson expected.words[i]?,toJson actual.words[i]?⟩
  if let some i := differingIndex? expected.edits actual.edits then
    return some ⟨[toJson "edits",toJson abi.edits[i]!.name],"value",
      toJson (expected.edits[i]?.map Prod.snd), toJson (actual.edits[i]?.map Prod.snd)⟩
  if let some i := differingIndex? expected.regions actual.regions then
    let slots := abi.arguments.filter (·.byteRegion == some true)
    let name := (slots[i]?.map (toJson ·.name)).getD (toJson i)
    let path := [toJson "mutableBytes",name]
    if let (some xs,some ys) := (expected.regions[i]?,actual.regions[i]?) then
      if let some j := differingIndex? xs ys then
        return some ⟨path ++ [toJson j],"value",toJson xs[j]?,toJson ys[j]?⟩
    return some ⟨path,"value",toJson expected.regions[i]?,toJson actual.regions[i]?⟩
  return none

private def readExpected? (abi : HostCall) (j : Json) : Option Observation := do
  let status ← (j.getObjValAs? String "status").toOption
  let result ← (j.getObjVal? "result").toOption
  let words ← if status == "err" then some (Array.replicate abi.outputs.size sentinel)
    else if let .ok n := result.getInt? then some #[n] else (fromJson? result).toOption
  let regions := (j.getObjValAs? (Array (Array Nat)) "mutableBytes").toOption.getD #[]
  let edits ← abi.edits.mapM fun f => do
    let named ← (j.getObjVal? "edits").toOption
    return (f.name, ← (named.getObjValAs? Int f.name).toOption)
  let o : Observation := ⟨status == "ok",words,regions,edits⟩
  guard (toJson o == j)
  return o

def expectedDifference (abi : HostCall) (j : Json) (actual : Observation) : Option ProbeDifference :=
  if let some expected := abi.readExpected? j then abi.firstDifference expected actual
  else some ⟨[],"shape",j,toJson actual⟩

def native (abi : HostCall) (output : String) : Result (Observation × Nat) := do
  let clock :: status :: rest := (output.splitOn "\n").dropLast | throw "invalid native observation"
  let some ns := clock.toNat? | throw "invalid native clock"
  let words ← (rest.take abi.outputs.size).mapM HostCall.decodeWord
  let tail := rest.drop abi.outputs.size
  let edits ← (abi.edits.toList.zip tail).mapM fun (f,text) => do
    return (f.name,f.rep.decode (← HostCall.decodeWord text))
  let regions ← (tail.drop abi.edits.size).mapM fun text => do
    return (← decodeHex text).data.map UInt8.toNat
  return (⟨status == "1",abi.integers (status == "1") words.toArray,regions.toArray,edits.toArray⟩,ns)

end Vive.Compiler.HostCall
