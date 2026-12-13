-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall
import Vive.Core.Native.HostABI.Publication

namespace Vive.Compiler.HostCall

private structure ArgumentC where
  actuals : List String
  declaration : Option String := none
  observe : List String := []

private def region (alignment index : Nat) (ty : Core.Ty) (values : List String) : ArgumentC :=
  let name := s!"data{index}"
  let size := toString values.length
  let initializer := if values.isEmpty then "0" else String.intercalate ", " values
  let (declaration,count) := match ty with
    | .view _ elt =>
      let t := Core.Native.objectName elt
      let n := s!"{size}/sizeof({t})"
      let decl := s!"{t} {name}[{if values.isEmpty then "1" else n}];\n  memcpy({name}, "
      (decl ++ "(uint8_t[]){" ++ initializer ++ "}, " ++ size ++ ");",n)
    | _ =>
      let t := if ty == Core.Ty.span then "uint64_t" else "uint8_t"
      (t ++ " " ++ name ++ "[] = {" ++ initializer ++ "};",size)
  let observe := if ty.isExclusiveView then
    [s!"  for (size_t i = 0; i < {size}; ++i) printf(\"%02x\", (unsigned)((uint8_t*)&{name})[i]);","  putchar('\\n');"] else []
  ⟨[name,count],some s!"  _Alignas({alignment}) {declaration}",observe⟩

private def argument (alignment i : Nat) (s : Core.Slot) (a : Argument) : ArgumentC :=
  let scalar := fun (ty value : String) =>
    if s.hostEdit then
      {actuals := [s!"&in{i}"], declaration := some s!"  {ty} in{i} = {value};" : ArgumentC}
    else {actuals := [value]}
  let number := fun (rep : Core.IntRep) (n : UInt64) => scalar rep.ctype s!"({rep.ctype})UINT64_C({n})"
  match a.value with
  | .word rep n => number rep n
  | .fp p bits => number p.hostRep bits.toNat.toUInt64
  | .boolean b => scalar "bool" (toString b)
  | .bytes data _ => region alignment i s.ty (data.data.toList.map (toString ·.toNat))
  | .span data => region alignment i s.ty (data.toList.map fun n => s!"UINT64_C({n})")

private def write (x : String) := s!"  printf(\"%\" PRIu64 \"\\n\", (uint64_t){x});"

/-- Empty windows keep their parent address. Verify it and the extent before reading. -/
private def showWindow := "static void window(const uint8_t *p, size_t n, const uint8_t *want, size_t size, size_t bytes, bool live) {
  if (!live) puts(!p && n == SIZE_MAX ? \"untouched\" : \"overwritten\");
  else if (n != size) printf(\"window length %zu\\n\", n);
  else if (p != want) puts(\"wrong window origin\");
  else {
    printf(\"hex:\");
    for (size_t i = 0; i < bytes; ++i) printf(\"%02x\", (unsigned)p[i]);
    putchar('\\n');
  }
}"

structure Window where
  input : Nat
  start : Nat
  count : Nat
  bytes : Nat

abbrev Windows := Std.HashMap Nat Window

def caller (abi : HostCall) (entry : Core.Proc) (windows : Windows) (alignment : Nat) (header : String) : String :=
  let live := entry.args.zipIdx.filter (·.1.live)
  let arguments := (live.zip abi.arguments).map fun ((s,i),a) => argument alignment i s a
  let byValue := !abi.results.no.isEmpty
  let plan := Core.Native.HostABI.Publication.ofSlots "vive_probe" byValue abi.results abi.label
  let actuals := arguments.flatMap (·.actuals) ++ plan.pointers.map ("&" ++ ·.name)
  let declarations := ["#define _POSIX_C_SOURCE 200809L", "#ifdef __APPLE__", "#define _DARWIN_C_SOURCE", "#endif",
    "#include <stdint.h>","#include <stdbool.h>","#include <string.h>",
    "#include <stddef.h>","#include <stdio.h>","#include <inttypes.h>","#include <time.h>",
    header, if abi.results.fields.any (·.1.ty.isWindow) then showWindow else "",
    "#ifndef CLOCK_MONOTONIC_RAW", "#define CLOCK_MONOTONIC_RAW CLOCK_MONOTONIC", "#endif",
    "static uint64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec; }",
    "int main(void) {"] ++ arguments.filterMap (·.declaration) ++ plan.pointers.map fun lane =>
      if let some rep := lane.carrier.hostResultRep? then
        s!"  {rep.ctype} {lane.name} = ({rep.ctype})UINT64_MAX;"
      else
        let ty := if lane.carrier.isExclusiveView then "vv_mutbytes" else "vv_bytes"
        "  " ++ ty ++ " " ++ lane.name ++ " = {NULL, SIZE_MAX};"
  let ret := if byValue then "struct vive_probe_result reply" else "bool ok"
  let call := ["  uint64_t begin = now();", s!"  {ret} = vive_probe({String.intercalate ", " actuals});",
    "  uint64_t elapsed = now() - begin;"] ++
    (if byValue then ["  bool ok = reply.ok;", "  if (ok == reply.refused) return 1;"] else []) ++
    ["  printf(\"%\" PRIu64 \"\\n%d\\n\", elapsed, (int)ok);"]
  let showField := fun (l : Core.Native.HostABI.Lane) =>
    let x := if byValue then "reply." ++ l.name else l.name
    if l.carrier.isWindow then
      let address := match windows[l.index]? with
        | some w => s!"(const uint8_t*)&data{w.input} + {w.start}, {w.count}, {w.bytes}"
        | none => "NULL, 0, 0"
      s!"  window({x}.data, {x}.len, {address}, {if byValue then "true" else "ok"});"
    else write x
  let results := if byValue then
      ["  if (ok) {"] ++ plan.lanes.map showField ++ ["  } else {"] ++ plan.errors.map showField ++ ["  }"]
    else plan.lanes.map showField
  let edits := abi.edits.map fun (_,i) => write s!"in{i}"
  String.intercalate "\n" (declarations ++ call ++ results ++ edits ++ arguments.flatMap (·.observe) ++ ["}",""])

end Vive.Compiler.HostCall
