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
  input : HostInput
  types : List String
  actuals : List String
  declaration : Option String := none
  byteRegion : Option Bool := none

private def argument (s : Slot) (text : String) (index : Nat) : Result ProbeArgument := do
  if s.ty == .word then
    let n ← Reference.parseWordInput text
    return ⟨.word n,["uint64_t"],[s!"UINT64_C({n})"],none,none⟩
  let (ty,input,values,region) ← match s.ty with
    | .bytes | .mutbytes => do
      unless text.startsWith "hex:" do throw s!"{s.name} expects hex: followed by byte pairs"
      let data := ByteArray.mk (← bytes (text.drop 4).toList).toArray
      let writable := s.ty == .mutbytes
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
  return ⟨input,[pointer,"size_t"],[name,toString values.length],
    some ("  " ++ ty ++ " " ++ name ++ "[] = {" ++ initializer ++ "};"),region⟩

structure ProbeABI where
  arguments : List ProbeArgument
  outputs : Nat

def ProbeABI.prepare (p : Checked) (r : Request) : Result ProbeABI := do
  let d := (← p.entry r.root).decl
  let outputs ← d.hostSuccessResults
  unless outputs.all (fun (s,_) => s.ty == .word && d.isFreshSuccessResult s) do
    throw "use an external oracle for this result ABI"
  let live := d.args.filter (·.live)
  unless live.length == r.inputs.length do throw s!"{r.root} expects {live.length} inputs"
  return ⟨← (live.zip r.inputs).zipIdx.mapM (fun ((s,text),i) => argument s text i),outputs.length⟩

private def observed (ok : Bool) (words : List Nat) (regions : List (List Nat)) :=
  let value := if !ok then Json.null else match words with | [n] => toJson n | ns => toJson ns
  Json.mkObj ([("status",toJson (if ok then "ok" else "err")),("result",value)] ++
    (if regions.isEmpty then [] else [("mutableBytes",toJson regions)]))

def ProbeABI.reference (abi : ProbeABI) (p : Checked) (root : String) : Result Json := do
  let (report,regions) ← runHostObserved p root (abi.arguments.map (·.input))
  if let some fault := report.fault then throw fault
  let mutableBytes := ((abi.arguments.filterMap (·.byteRegion)).zip regions.toList).filterMap
    fun (writable,data) => if writable then some (data.data.toList.map (·.toNat)) else none
  return observed report.ok (report.outputs.map (·.2.toNat)) mutableBytes

def ProbeABI.refused (abi : ProbeABI) : Json :=
  let bytes := abi.arguments.filterMap fun a => match a.input with
    | .mutbytes data => some (data.data.toList.map (·.toNat)) | _ => none
  observed false [] bytes

def ProbeABI.caller (abi : ProbeABI) : String := Id.run do
  let indices := List.range abi.outputs
  let types := abi.arguments.flatMap (·.types) ++ indices.map fun _ => "uint64_t *"
  let actuals := abi.arguments.flatMap (·.actuals) ++ indices.map fun i => s!"&out{i}"
  let mut lines := ["#define _POSIX_C_SOURCE 200809L", "#ifdef __APPLE__", "#define _DARWIN_C_SOURCE", "#endif",
    "#include <stdint.h>","#include <stdbool.h>",
    "#include <stddef.h>","#include <stdio.h>","#include <inttypes.h>","#include <time.h>",
    s!"extern bool vive_probe({if types.isEmpty then "void" else String.intercalate ", " types});",
    "#ifndef CLOCK_MONOTONIC_RAW", "#define CLOCK_MONOTONIC_RAW CLOCK_MONOTONIC", "#endif",
    "static uint64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec; }",
    "int main(void) {"] ++ abi.arguments.filterMap (·.declaration) ++ indices.map fun i => s!"  uint64_t out{i} = UINT64_MAX;"
  lines := lines ++ ["  uint64_t begin = now();", s!"  bool ok = vive_probe({String.intercalate ", " actuals});",
    "  uint64_t elapsed = now() - begin;", "  printf(\"%\" PRIu64 \"\\n%d\\n\", elapsed, (int)ok);"]
  for i in indices do lines := lines ++ [s!"  printf(\"%\" PRIu64 \"\\n\", out{i});"]
  for a in abi.arguments do
    if a.byteRegion == some true then
      let [name,size] := a.actuals | unreachable!
      lines := lines ++ [s!"  for (size_t i = 0; i < {size}; ++i) printf(\"%02x\", (unsigned){name}[i]);","  putchar('\\n');"]
  return String.intercalate "\n" (lines ++ ["}",""])

def ProbeABI.native (abi : ProbeABI) (output : String) : Result (Json × Nat) := do
  let clock :: status :: rest := (output.splitOn "\n").dropLast | throw "invalid native observation"
  let some ns := clock.toNat? | throw "invalid native clock"
  let words ← (rest.take abi.outputs).mapM Reference.parseWordInput
  let regions ← (rest.drop abi.outputs).mapM fun text => do return (← bytes text.toList).map (·.toNat)
  if status == "0" && words.any (· != UInt64.ofNat (2^64-1)) then
    return (Json.mkObj [("status",toJson "clobbered"),("outputs",toJson (words.map (·.toNat)))],ns)
  return (observed (status == "1") (words.map (·.toNat)) regions,ns)

end Vive.Compiler.Opt
