-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall
import Vive.Core.Native.HostABI.Publication

namespace Vive.Compiler.HostCall

private structure ArgumentC where
  actuals : List String
  declaration : Option String := none
  observe : List String := []

private def region (index : Nat) (ty : String) (values : List String) (writable : Bool) : ArgumentC :=
  let name := s!"data{index}"
  let size := toString values.length
  let initializer := if values.isEmpty then "0" else String.intercalate ", " values
  let observe := if writable then
    [s!"  for (size_t i = 0; i < {size}; ++i) printf(\"%02x\", (unsigned){name}[i]);","  putchar('\\n');"] else []
  ⟨[name,size],some ("  " ++ ty ++ " " ++ name ++ "[] = {" ++ initializer ++ "};"),observe⟩

private def argument (i : Nat) (s : Core.Slot) (a : Argument) : ArgumentC :=
  let scalar := fun (ty value : String) =>
    if s.hostEdit then
      {actuals := [s!"&in{i}"], declaration := some s!"  {ty} in{i} = {value};" : ArgumentC}
    else {actuals := [value]}
  let number := fun (rep : Core.IntRep) (n : UInt64) => scalar rep.ctype s!"({rep.ctype})UINT64_C({n})"
  match a.value with
  | .word rep n => number rep n
  | .fp p bits => number p.hostRep bits.toNat.toUInt64
  | .boolean b => scalar "bool" (toString b)
  | .bytes data writable => region i "uint8_t" (data.data.toList.map (toString ·.toNat)) writable
  | .span data => region i "uint64_t" (data.toList.map fun n => s!"UINT64_C({n})") false

private def write (x : String) := s!"  printf(\"%\" PRIu64 \"\\n\", (uint64_t){x});"

def caller (abi : HostCall) (entry : Core.Proc) (header : String) : String :=
  let live := entry.args.zipIdx.filter (·.1.live)
  let arguments := (live.zip abi.arguments).map fun ((s,i),a) => argument i s a
  let byValue := !abi.errors.isEmpty
  let indices := if byValue then [] else List.range abi.outputs.size
  let actuals := arguments.flatMap (·.actuals) ++ indices.map fun i => s!"&out{i}"
  let declarations := ["#define _POSIX_C_SOURCE 200809L", "#ifdef __APPLE__", "#define _DARWIN_C_SOURCE", "#endif",
    "#include <stdint.h>","#include <stdbool.h>",
    "#include <stddef.h>","#include <stdio.h>","#include <inttypes.h>","#include <time.h>",
    header,
    "#ifndef CLOCK_MONOTONIC_RAW", "#define CLOCK_MONOTONIC_RAW CLOCK_MONOTONIC", "#endif",
    "static uint64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec; }",
    "int main(void) {"] ++ arguments.filterMap (·.declaration) ++ indices.map fun i =>
      let ty := abi.outputs[i]!.rep.ctype
      s!"  {ty} out{i} = ({ty})UINT64_MAX;"
  let ret := if byValue then "struct vive_probe_result reply" else "bool ok"
  let call := ["  uint64_t begin = now();", s!"  {ret} = vive_probe({String.intercalate ", " actuals});",
    "  uint64_t elapsed = now() - begin;"] ++
    (if byValue then ["  bool ok = reply.ok;", "  if (ok == reply.refused) return 1;"] else []) ++
    ["  printf(\"%\" PRIu64 \"\\n%d\\n\", elapsed, (int)ok);"]
  let results := if byValue then
      let roles := entry.hostResults (Core.vacantParams entry.args.zipIdx)
      let plan := Core.Native.HostABI.Publication.ofSlots "vive_probe" true roles entry.hostLabel
      let showField := fun (l : Core.Native.HostABI.Lane) => "  " ++ write ("reply." ++ l.name)
      ["  if (ok) {"] ++ plan.lanes.map showField ++ ["  } else {"] ++ plan.errors.map showField ++ ["  }"]
    else indices.map fun i => write s!"out{i}"
  let edits := abi.edits.toList.map fun f => write s!"in{f.index}"
  String.intercalate "\n" (declarations ++ call ++ results ++ edits ++ arguments.flatMap (·.observe) ++ ["}",""])

end Vive.Compiler.HostCall
