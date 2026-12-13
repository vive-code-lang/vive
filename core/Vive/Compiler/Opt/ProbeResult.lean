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
  if let some i := differingIndex? expected.values actual.values then
    let (key,fields) := if expected.ok then ("result",abi.results.yes) else ("error",abi.results.no)
    let name := (fields[i]?.map fun (s,_) => toJson (abi.label s.name)).getD (toJson i)
    let got := actual.values[i]?
    let kind := match got with
      | some (.str text) => if text.startsWith "hex:" then "value" else "window"
      | _ => "value"
    return some ⟨[toJson key,name],kind,toJson expected.values[i]?,toJson got⟩
  if let some i := differingIndex? expected.edits actual.edits then
    return some ⟨[toJson "edits",toJson (abi.label abi.edits[i]!.1.name)],"value",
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
  let ok := status == "ok"
  let values ← if !ok && abi.results.no.isEmpty then pure #[] else do
    let payload ← (j.getObjVal? (if ok then "result" else "error")).toOption
    pure ((payload.getArr?.toOption).getD #[payload])
  let regions := (j.getObjValAs? (Array (Array Nat)) "mutableBytes").toOption.getD #[]
  let edits ← abi.edits.toArray.mapM fun (s,_) => do
    let name := abi.label s.name
    let named ← (j.getObjVal? "edits").toOption
    return (name, ← (named.getObjVal? name).toOption)
  let o : Observation := ⟨ok,values,edits,regions⟩
  guard (toJson o == j)
  return o

def expectedDifference (abi : HostCall) (j : Json) (actual : Observation) : Option ProbeDifference :=
  if let some expected := abi.readExpected? j then abi.firstDifference expected actual
  else some ⟨[],"shape",j,toJson actual⟩

private def sentinel (s : Slot) : Json :=
  if s.ty.isByteView then .str "untouched" else toJson (2^64 - 1 : Nat)

private def carrier (s : Slot) (text : String) (withheld := false) : Result Json := do
  let some rep := s.ty.hostResultRep? | return .str text
  let n := rep.decode (← decodeWord text)
  return if withheld && n == rep.decode 0xffffffffffffffff then sentinel s else toJson n

def native (abi : HostCall) (expected : Observation) (output : String) :
    Result (Json × Nat × Option ProbeDifference) := do
  let clock :: status :: rest := (output.splitOn "\n").dropLast | throw "invalid native observation"
  let some ns := clock.toNat? | throw "invalid native clock"
  let ok := status == "1"
  let withheld := !ok && abi.results.no.isEmpty
  let fields := if ok || withheld then abi.results.yes else abi.results.no
  let payload ← (fields.zip rest).mapM fun ((s,_),text) => carrier s text withheld
  if withheld && !expected.ok then
    for (s,_) in fields, value in payload do
      unless value == sentinel s do
        let report := Json.mkObj [("status",toJson "clobbered"),("outputs",toJson payload)]
        return (report,ns,some ⟨[toJson "refusal",toJson (abi.label s.name)],"clobbered",sentinel s,value⟩)
  let tail := rest.drop fields.length
  let edits ← (abi.edits.zip tail).mapM fun ((s,_),text) => do return (abi.label s.name, ← carrier s text)
  let regions ← (tail.drop abi.edits.length).mapM fun text => do return (← decodeHex text).data.map UInt8.toNat
  let actual : Observation := ⟨ok,if withheld then #[] else payload.toArray,edits.toArray,regions.toArray⟩
  return (toJson actual,ns,abi.firstDifference expected actual)

end Vive.Compiler.HostCall
