-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall

namespace Vive.Compiler.HostCall

private structure ArgumentC where
  parameters : List (String × String)
  declaration : Option String := none
  observe : List String := []

private def region (index : Nat) (ty : String) (values : List String) (writable : Bool) : ArgumentC :=
  let name := s!"data{index}"
  let size := toString values.length
  let initializer := if values.isEmpty then "0" else String.intercalate ", " values
  let pointer := (if writable then "" else "const ") ++ ty ++ " *"
  let observe := if writable then
    [s!"  for (size_t i = 0; i < {size}; ++i) printf(\"%02x\", (unsigned){name}[i]);","  putchar('\\n');"] else []
  ⟨[(pointer,name),("size_t",size)],some ("  " ++ ty ++ " " ++ name ++ "[] = {" ++ initializer ++ "};"),observe⟩

private def argument (i : Nat) (s : Core.Slot) (a : Argument) : ArgumentC :=
  let scalar := fun (ty value : String) =>
    if s.hostEdit then
      {parameters := [(ty ++ " *",s!"&in{i}")], declaration := some s!"  {ty} in{i} = {value};" : ArgumentC}
    else {parameters := [(ty,value)]}
  let number := fun (rep : Core.IntRep) (n : UInt64) => scalar rep.ctype s!"({rep.ctype})UINT64_C({n})"
  match a.value with
  | .word rep n => number rep n
  | .fp p bits => number p.hostRep bits.toNat.toUInt64
  | .boolean b => scalar "bool" (toString b)
  | .bytes data writable => region i "uint8_t" (data.data.toList.map (toString ·.toNat)) writable
  | .span data => region i "uint64_t" (data.toList.map fun n => s!"UINT64_C({n})") false

def caller (abi : HostCall) (entry : Core.Proc) : String :=
  let live := entry.args.zipIdx.filter (·.1.live)
  let arguments := (live.zip abi.arguments).map fun ((s,i),a) => argument i s a
  let indices := List.range abi.outputs.size
  let parameters := arguments.flatMap (·.parameters) ++ indices.map fun i =>
    (abi.outputs[i]!.rep.ctype ++ " *",s!"&out{i}")
  let types := parameters.map Prod.fst
  let actuals := parameters.map Prod.snd
  let declarations := ["#define _POSIX_C_SOURCE 200809L", "#ifdef __APPLE__", "#define _DARWIN_C_SOURCE", "#endif",
    "#include <stdint.h>","#include <stdbool.h>",
    "#include <stddef.h>","#include <stdio.h>","#include <inttypes.h>","#include <time.h>",
    s!"extern bool vive_probe({if types.isEmpty then "void" else String.intercalate ", " types});",
    "#ifndef CLOCK_MONOTONIC_RAW", "#define CLOCK_MONOTONIC_RAW CLOCK_MONOTONIC", "#endif",
    "static uint64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec; }",
    "int main(void) {"] ++ arguments.filterMap (·.declaration) ++ indices.map fun i =>
      let ty := abi.outputs[i]!.rep.ctype
      s!"  {ty} out{i} = ({ty})UINT64_MAX;"
  let call := ["  uint64_t begin = now();", s!"  bool ok = vive_probe({String.intercalate ", " actuals});",
    "  uint64_t elapsed = now() - begin;", "  printf(\"%\" PRIu64 \"\\n%d\\n\", elapsed, (int)ok);"]
  let values := indices.map (fun i => s!"out{i}") ++ abi.edits.toList.map fun f => s!"in{f.index}"
  let results := values.map fun x => s!"  printf(\"%\" PRIu64 \"\\n\", (uint64_t){x});"
  String.intercalate "\n" (declarations ++ call ++ results ++ arguments.flatMap (·.observe) ++ ["}",""])

end Vive.Compiler.HostCall
