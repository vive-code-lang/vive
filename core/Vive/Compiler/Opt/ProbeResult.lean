-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall
import Vive.Compiler.Opt.ProbeCase

namespace Vive.Compiler.HostCall
open Core Lean Opt

private def differingIndex? [BEq α] (xs ys : Array α) : Option Nat := Id.run do
  for i in [:max xs.size ys.size] do
    if xs[i]? != ys[i]? then return some i
  return none

/-- Compare the selected exit, its payload and edits by source name. -/
def firstDifference (abi : HostCall) (expected actual : Observation) : Option ProbeDifference := Id.run do
  if expected.ok != actual.ok then
    return some ⟨[toJson "status"],"status",toJson expected.status,toJson actual.status⟩
  let (key,fields,xs,ys) := if expected.ok then ("result",abi.outputs,expected.words,actual.words)
    else if abi.errors.isEmpty then ("refusal",abi.outputs,expected.words,actual.words)
    else ("error",abi.errors,expected.errors,actual.errors)
  if let some i := differingIndex? xs ys then
    let name := (fields[i]?.map (toJson ·.name)).getD (toJson i)
    let kind := if key == "refusal" then "clobbered" else "value"
    return some ⟨[toJson key,name],kind,toJson xs[i]?,toJson ys[i]?⟩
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

private def payload? (j : Json) (key : String) : Option (Array Int) := do
  let value ← (j.getObjVal? key).toOption
  if let .ok n := value.getInt? then some #[n] else (fromJson? value).toOption

private def readExpected? (abi : HostCall) (j : Json) : Option Observation := do
  let status ← (j.getObjValAs? String "status").toOption
  let ok := status == "ok"
  let words ← if ok then payload? j "result" else some abi.withheld
  let errors ← if ok || abi.errors.isEmpty then some #[] else payload? j "error"
  let regions := (j.getObjValAs? (Array (Array Nat)) "mutableBytes").toOption.getD #[]
  let edits ← abi.edits.mapM fun f => do
    let named ← (j.getObjVal? "edits").toOption
    return (f.name, ← (named.getObjValAs? Int f.name).toOption)
  let o : Observation := ⟨ok,words,errors,regions,edits⟩
  guard (toJson o == j)
  return o

def expectedDifference (abi : HostCall) (j : Json) (actual : Observation) : Option ProbeDifference :=
  if let some expected := abi.readExpected? j then abi.firstDifference expected actual
  else some ⟨[],"shape",j,toJson actual⟩

def native (abi : HostCall) (output : String) : Result (Observation × Nat) := do
  let clock :: status :: rest := (output.splitOn "\n").dropLast | throw "invalid native observation"
  let some ns := clock.toNat? | throw "invalid native clock"
  let ok := status == "1"
  let failure := !ok && !abi.errors.isEmpty
  let fields := if failure then abi.errors else abi.outputs
  let payload ← (fields.toList.zip rest).mapM fun (f,text) => do
    let value := f.rep.decode (← HostCall.decodeWord text)
    return if !ok && !failure && value == f.rep.decode 0xffffffffffffffff then sentinel else value
  let words := if failure then #[] else payload.toArray
  let errors := if failure then payload.toArray else #[]
  let tail := rest.drop fields.size
  let edits ← (abi.edits.toList.zip tail).mapM fun (f,text) => do
    return (f.name,f.rep.decode (← HostCall.decodeWord text))
  let regions ← (tail.drop abi.edits.size).mapM fun text => do
    return (← decodeHex text).data.map UInt8.toNat
  return (⟨ok,words,errors,regions.toArray,edits.toArray⟩,ns)

end Vive.Compiler.HostCall
