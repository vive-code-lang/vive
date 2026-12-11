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

private def number (rep : Core.IntRep) (n : UInt64) : ArgumentC :=
  {parameters := [(rep.ctype,s!"({rep.ctype})UINT64_C({n})")]}

private def argument (i : Nat) (a : Argument) : ArgumentC :=
  match a.value with
  | .word rep n => number rep n
  | .fp p bits => number p.hostRep bits.toNat.toUInt64
  | .boolean b => {parameters := [("bool",toString b)]}
  | .bytes data writable => region i "uint8_t" (data.data.toList.map (toString ·.toNat)) writable
  | .span data => region i "uint64_t" (data.toList.map fun n => s!"UINT64_C({n})") false

def caller (abi : HostCall) : String :=
  let arguments := abi.arguments.mapIdx argument
  let indices := List.range abi.outputs.size
  let parameters := arguments.flatMap (·.parameters) ++ indices.map fun i =>
    (abi.outputs[i]!.2.ctype ++ " *",s!"&out{i}")
  let types := parameters.map Prod.fst
  let actuals := parameters.map Prod.snd
  let declarations := ["#define _POSIX_C_SOURCE 200809L", "#ifdef __APPLE__", "#define _DARWIN_C_SOURCE", "#endif",
    "#include <stdint.h>","#include <stdbool.h>",
    "#include <stddef.h>","#include <stdio.h>","#include <inttypes.h>","#include <time.h>",
    s!"extern bool vive_probe({if types.isEmpty then "void" else String.intercalate ", " types});",
    "#ifndef CLOCK_MONOTONIC_RAW", "#define CLOCK_MONOTONIC_RAW CLOCK_MONOTONIC", "#endif",
    "static uint64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec; }",
    "int main(void) {"] ++ arguments.filterMap (·.declaration) ++ indices.map fun i => s!"  {abi.outputs[i]!.2.ctype} out{i} = ({abi.outputs[i]!.2.ctype})UINT64_MAX;"
  let call := ["  uint64_t begin = now();", s!"  bool ok = vive_probe({String.intercalate ", " actuals});",
    "  uint64_t elapsed = now() - begin;", "  printf(\"%\" PRIu64 \"\\n%d\\n\", elapsed, (int)ok);"]
  let results := indices.map fun i => s!"  printf(\"%\" PRIu64 \"\\n\", (uint64_t)out{i});"
  String.intercalate "\n" (declarations ++ call ++ results ++ arguments.flatMap (·.observe) ++ ["}",""])

end Vive.Compiler.HostCall
