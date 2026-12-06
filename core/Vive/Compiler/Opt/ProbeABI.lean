import Vive.Compiler.Opt.Inspect
import Vive.Core.Reference.WordEntry

namespace Vive.Compiler.Opt
open Core Lean

private def nibble (c : Char) : Result Nat := do
  if c.isDigit then return c.toNat - '0'.toNat
  let c := c.toLower
  if 'a' ≤ c && c ≤ 'f' then return c.toNat - 'a'.toNat + 10
  throw "expected a hexadecimal byte"

private def bytes (chars : List Char) : Result (List UInt8) := go chars [] where
  go : List Char → List UInt8 → Result (List UInt8)
    | [], acc => pure acc.reverse
    | hi :: lo :: rest, acc => do go rest (((← nibble hi)*16 + (← nibble lo)).toUInt8 :: acc)
    | [_], _ => throw "hex input needs two digits per byte"

structure ProbeArgument where
  name : String
  input : HostInput
  types : List String
  actuals : List String
  declaration : Option String := none
  byteRegion : Option Bool := none

def ProbeArgument.word? (a : ProbeArgument) : Option UInt64 :=
  match a.input with
  | .word n => some n
  | _ => none

def ProbeArgument.prepare (s : Slot) (text : String) (index : Nat) : Result ProbeArgument := do
  if let some d := s.ty.intDomain? then
    let n ← Reference.parseIntInput s.ty text
    return ⟨s.name,.word n,[d.rep.ctype],[s!"({d.rep.ctype})UINT64_C({n})"],none,none⟩
  let (ty,input,values,region) ← match s.ty with
    | .bytes | .mutbytes | .packedBytes .. => do
      unless text.startsWith "hex:" do throw s!"{s.name} expects hex: followed by byte pairs"
      let data := ByteArray.mk (← bytes (text.drop 4).toList).toArray
      let writable := s.ty.isExclusiveView
      pure ("uint8_t",if writable then HostInput.mutbytes data else .bytes data,
        data.data.toList.map (toString ·.toNat),some writable)
    | .span => do
      unless text.startsWith "span:" do throw s!"{s.name} expects span: followed by comma-separated words"
      let payload := (text.drop 5)
      let ws ← if payload.isEmpty then pure [] else (payload.splitOn ",").mapM Reference.parseWordInput
      pure ("uint64_t",HostInput.span ws.toArray.toSubarray,ws.map (fun w => s!"UINT64_C({w})"),none)
    | _ => throw s!"{s.name}: use an external oracle for {s.ty.spelling} inputs"
  let name := s!"data{index}"
  let initializer := if values.isEmpty then "0" else String.intercalate ", " values
  let pointer := (if region == some true then "" else "const ") ++ ty ++ " *"
  return ⟨s.name,input,[pointer,"size_t"],[name,toString values.length],
    some ("  " ++ ty ++ " " ++ name ++ "[] = {" ++ initializer ++ "};"),region⟩

structure ProbeABI where
  arguments : List ProbeArgument
  outputs : Array (String × IntRep)

def ProbeABI.prepare (p : Checked) (r : Request) : Result ProbeABI := do
  let d := (← p.entry r.root).decl
  let outputs ← d.hostSuccessResults
  unless outputs.all (fun (s,_) => s.ty.intDomain?.isSome && d.isFreshSuccessResult s) do
    throw "use an external oracle for this result ABI"
  let live := d.args.filter (·.live)
  unless live.length == r.inputs.length do throw s!"{r.root} expects {live.length} inputs"
  let args ← (live.zip r.inputs).zipIdx.mapM fun ((s,text),i) => ProbeArgument.prepare s text i
  return ⟨args,outputs.toArray.map fun (s,_) => (s.name,s.ty.intDomain?.get!.rep)⟩

/-- The output pointers are observable on both exits. On refusal the caller
    expects to find the sentinel it wrote before the call. -/
structure ProbeObservation where
  ok : Bool
  words : Array Int
  regions : Array (Array Nat)

private def sentinel : Int := 2^64 - 1

private def ProbeObservation.status (o : ProbeObservation) : String :=
  if o.ok then "ok" else "err"

instance : ToJson ProbeObservation where
  toJson o := Id.run do
    if !o.ok && o.words.any (· != sentinel) then
      return Json.mkObj [("status",toJson "clobbered"),("outputs",toJson o.words)]
    let result := if !o.ok then Json.null else
      if o.words.size == 1 then toJson o.words[0]! else toJson o.words
    return Json.mkObj ([("status",toJson o.status),("result",result)] ++
      (if o.regions.isEmpty then [] else [("mutableBytes",toJson o.regions)]))

private def ProbeABI.integers (abi : ProbeABI) (ok : Bool) (values : Array UInt64) : Array Int :=
  values.mapIdx fun i raw =>
    let rep := abi.outputs[i]!.2
    let value := rep.decode raw
    if !ok && value == rep.decode 0xffffffffffffffff then sentinel else value

def ProbeABI.observe (abi : ProbeABI) (result : RunReport × Array ByteArray) : Result ProbeObservation := do
  let (report,regions) := result
  if let some fault := report.fault then throw fault
  let words := if report.ok then abi.integers true (report.outputs.toArray.map Prod.snd)
    else Array.replicate abi.outputs.size sentinel
  let mutableBytes := ((abi.arguments.filterMap (·.byteRegion)).zip regions.toList).filterMap
    fun (writable,data) => if writable then some (data.data.map UInt8.toNat) else none
  return ⟨report.ok,words,mutableBytes.toArray⟩

def ProbeABI.observeReference (abi : ProbeABI) (p : Checked) (root : String) (fuel := 100000) : Result ProbeObservation := do
  abi.observe (← runHostObserved p root (abi.arguments.map (·.input)) fuel)

def ProbeABI.reference (abi : ProbeABI) (p : Checked) (root : String) (fuel := 100000) : Result Json :=
  toJson <$> abi.observeReference p root fuel

def ProbeABI.refused (abi : ProbeABI) : Json :=
  let regions := abi.arguments.filterMap fun a => match a.input with
    | .mutbytes data => some (data.data.map UInt8.toNat) | _ => none
  toJson (ProbeObservation.mk false (Array.replicate abi.outputs.size sentinel) regions.toArray)

structure ProbeDifference where
  path : List Json
  kind : String
  expected : Json
  actual : Json
  deriving ToJson, FromJson

structure ProbeFailure where
  stage : String
  difference : ProbeDifference
  deriving ToJson, FromJson

private def differingIndex? [BEq α] (xs ys : Array α) : Option Nat := Id.run do
  for i in [:max xs.size ys.size] do
    if xs[i]? != ys[i]? then return some i
  return none

/-- Compare exits, then output pointers in declaration order, then writable
    regions in argument order. Slot names survive removal of other formals. -/
def ProbeABI.firstDifference (abi : ProbeABI) (expected actual : ProbeObservation) : Option ProbeDifference := Id.run do
  if expected.ok != actual.ok then
    return some ⟨[toJson "status"],"status",toJson expected.status,toJson actual.status⟩
  if let some i := differingIndex? expected.words actual.words then
    let (field,kind) := if expected.ok then ("result","value") else ("refusal","clobbered")
    let name := (abi.outputs[i]?.map (toJson ·.1)).getD (toJson i)
    return some ⟨[toJson field,name],kind,toJson expected.words[i]?,toJson actual.words[i]?⟩
  if let some i := differingIndex? expected.regions actual.regions then
    let slots := abi.arguments.filter (·.byteRegion == some true)
    let name := (slots[i]?.map (toJson ·.name)).getD (toJson i)
    let path := [toJson "mutableBytes",name]
    if let (some xs,some ys) := (expected.regions[i]?,actual.regions[i]?) then
      if let some j := differingIndex? xs ys then
        return some ⟨path ++ [toJson j],"value",toJson xs[j]?,toJson ys[j]?⟩
    return some ⟨path,"value",toJson expected.regions[i]?,toJson actual.regions[i]?⟩
  return none

private def ProbeABI.readExpected? (abi : ProbeABI) (j : Json) : Option ProbeObservation := do
  let status ← (j.getObjValAs? String "status").toOption
  let result ← (j.getObjVal? "result").toOption
  let words ← if status == "err" then some (Array.replicate abi.outputs.size sentinel)
    else if let .ok n := result.getInt? then some #[n] else (fromJson? result).toOption
  let regions := (j.getObjValAs? (Array (Array Nat)) "mutableBytes").toOption.getD #[]
  let o : ProbeObservation := ⟨status == "ok",words,regions⟩
  guard (toJson o == j)
  return o

def ProbeABI.expectedDifference (abi : ProbeABI) (j : Json) (actual : ProbeObservation) : Option ProbeDifference :=
  if let some expected := abi.readExpected? j then abi.firstDifference expected actual
  else some ⟨[],"shape",j,toJson actual⟩

def ProbeABI.caller (abi : ProbeABI) : String := Id.run do
  let indices := List.range abi.outputs.size
  let types := abi.arguments.flatMap (·.types) ++ indices.map fun i => abi.outputs[i]!.2.ctype ++ " *"
  let actuals := abi.arguments.flatMap (·.actuals) ++ indices.map fun i => s!"&out{i}"
  let mut lines := ["#define _POSIX_C_SOURCE 200809L", "#ifdef __APPLE__", "#define _DARWIN_C_SOURCE", "#endif",
    "#include <stdint.h>","#include <stdbool.h>",
    "#include <stddef.h>","#include <stdio.h>","#include <inttypes.h>","#include <time.h>",
    s!"extern bool vive_probe({if types.isEmpty then "void" else String.intercalate ", " types});",
    "#ifndef CLOCK_MONOTONIC_RAW", "#define CLOCK_MONOTONIC_RAW CLOCK_MONOTONIC", "#endif",
    "static uint64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec; }",
    "int main(void) {"] ++ abi.arguments.filterMap (·.declaration) ++ indices.map fun i => s!"  {abi.outputs[i]!.2.ctype} out{i} = ({abi.outputs[i]!.2.ctype})UINT64_MAX;"
  lines := lines ++ ["  uint64_t begin = now();", s!"  bool ok = vive_probe({String.intercalate ", " actuals});",
    "  uint64_t elapsed = now() - begin;", "  printf(\"%\" PRIu64 \"\\n%d\\n\", elapsed, (int)ok);"]
  for i in indices do lines := lines ++ [s!"  printf(\"%\" PRIu64 \"\\n\", (uint64_t)out{i});"]
  for a in abi.arguments do
    if a.byteRegion == some true then
      let [name,size] := a.actuals | unreachable!
      lines := lines ++ [s!"  for (size_t i = 0; i < {size}; ++i) printf(\"%02x\", (unsigned){name}[i]);","  putchar('\\n');"]
  return String.intercalate "\n" (lines ++ ["}",""])

def ProbeABI.native (abi : ProbeABI) (output : String) : Result (ProbeObservation × Nat) := do
  let clock :: status :: rest := (output.splitOn "\n").dropLast | throw "invalid native observation"
  let some ns := clock.toNat? | throw "invalid native clock"
  let words ← (rest.take abi.outputs.size).mapM Reference.parseWordInput
  let regions ← (rest.drop abi.outputs.size).mapM fun text => do
    return (← bytes text.toList).toArray.map UInt8.toNat
  return (⟨status == "1",abi.integers (status == "1") words.toArray,regions.toArray⟩,ns)

end Vive.Compiler.Opt
