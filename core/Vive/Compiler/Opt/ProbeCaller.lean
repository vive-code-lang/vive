-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall
import Vive.Core.Native.HostABI.Publication
import Vive.Core.Native.ObjectAccess

namespace Vive.Compiler.HostCall

private structure ArgumentC where
  actuals : List String
  declaration : Option String := none
  observe : List String := []

private def copyBytes (dest initializer size : String) :=
  "memcpy(" ++ dest ++ ", (uint8_t[]){" ++ initializer ++ "}, " ++ size ++ ");"

private def image (shape : Core.ObjectShape) (value : Core.Reference.Value) : List String :=
  let bytes := Core.Reference.writeObject shape ⟨Array.replicate shape.layout.size 0⟩ 0 value
  bytes.data.toList.map (toString ·.toNat)

private def region (alignment index : Nat) (ty : Core.Ty) (values : List String) : ArgumentC :=
  let name := s!"data{index}"
  let size := toString values.length
  let initializer := if values.isEmpty then "0" else String.intercalate ", " values
  let (declaration,count) := match ty with
    | .view _ elt | .slice elt =>
      let t := Core.Native.objectName elt
      let n := s!"{size}/sizeof({t})"
      let decl := s!"{t} {name}[{if values.isEmpty then "1" else n}];\n  "
      (decl ++ copyBytes name initializer size,n)
    | _ =>
      let t := if ty == Core.Ty.span then "uint64_t" else "uint8_t"
      (t ++ " " ++ name ++ "[] = {" ++ initializer ++ "};",size)
  let observe := if ty.isExclusiveView then [s!"  dump((const uint8_t *)&{name}, {size});"] else []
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
  | .object shape value =>
    match value with
    | .slice items .. =>
      if items.isEmpty then {actuals := ["NULL","0"]}
      else region alignment i s.ty (image (.array items.size shape) (.record items.toList))
    | _ =>
      let name := if s.ty matches .ref _ then s!"data{i}" else s!"in{i}"
      let bytes := image shape value.referent
      let decl := s!"  _Alignas({alignment}) {Core.Native.objectName s.ty.referent} {name}; " ++
        copyBytes ("&" ++ name) (String.intercalate "," bytes) (toString bytes.length)
      ⟨[if (Core.Native.Object.address? s).isSome then "&" ++ name else name],some decl,[]⟩

private def write (x : String) := s!"  printf(\"%\" PRIu64 \"\\n\", (uint64_t){x});"

private def dump := "static void dump(const uint8_t *p, size_t bytes) {
  for (size_t i = 0; i < bytes; ++i) printf(\"%02x\", (unsigned)p[i]);
  putchar('\\n');
}"

/-- Empty windows keep their parent address. Verify it and the extent before reading. -/
private def showWindow := "static void window(const uint8_t *p, size_t n, const uint8_t *want, size_t size, size_t bytes, bool live) {
  if (!live) puts(!p && n == SIZE_MAX ? \"untouched\" : \"overwritten\");
  else if (n != size) printf(\"window length %zu\\n\", n);
  else if (p != want) puts(\"wrong window origin\");
  else { printf(\"hex:\"); dump(p, bytes); }
}"

structure Window where
  input : Nat
  start : Nat
  count : Nat
  bytes : Nat

abbrev Windows := Std.HashMap Nat Window

def caller (abi : HostCall) (entry : Core.Proc) (windows : Windows)
    (objects : Std.HashMap Core.Ty Core.ObjectShape) (layout : Core.Native.Layout) (header : String) : String :=
  -- Reference models aligned bases, including for typed views over raw input.
  let alignment := layout.products.fold (fun a _ record => max a (record.alignment.getD 1)) 8
  let live := entry.args.zipIdx.filter (·.1.live)
  let arguments := (live.zip abi.arguments).map fun ((s,i),a) => argument alignment i s a
  let byValue := !abi.results.no.isEmpty
  let plan := Core.Native.HostABI.Publication.ofSlots "vive_probe" byValue abi.results abi.label
  let actuals := arguments.flatMap (·.actuals) ++ plan.pointers.map ("&" ++ ·.name)
  let borrowed := abi.results.fields.any (·.1.ty.isWindow)
  let declarations := ["#define _POSIX_C_SOURCE 200809L", "#ifdef __APPLE__", "#define _DARWIN_C_SOURCE", "#endif",
    "#include <stdint.h>","#include <stdbool.h>","#include <string.h>",
    "#include <stddef.h>","#include <stdio.h>","#include <inttypes.h>","#include <time.h>",
    header, if objects.isEmpty then "" else "#include \"vive_words.h\"",
    if borrowed || !objects.isEmpty || arguments.any (!·.observe.isEmpty) then dump else "",
    if borrowed then showWindow else "",
    "#ifndef CLOCK_MONOTONIC_RAW", "#define CLOCK_MONOTONIC_RAW CLOCK_MONOTONIC", "#endif",
    "static uint64_t now(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC_RAW, &t); return (uint64_t)t.tv_sec*1000000000 + t.tv_nsec; }",
    "int main(void) {"] ++ arguments.filterMap (·.declaration) ++ plan.pointers.map fun lane =>
      if let some rep := lane.carrier.hostResultRep? then
        s!"  {rep.ctype} {lane.name} = ({rep.ctype})UINT64_MAX;"
      else
        let decl := s!"  {layout.ctype lane.carrier} {lane.name}"
        if lane.carrier.isWindow then decl ++ " = {NULL, SIZE_MAX};"
        else decl ++ s!"; memset(&{lane.name}, 0xa5, sizeof {lane.name});"
  let ret := if byValue then "struct vive_probe_result reply" else "bool ok"
  let call := ["  uint64_t begin = now();", s!"  {ret} = vive_probe({String.intercalate ", " actuals});",
    "  uint64_t elapsed = now() - begin;"] ++
    (if byValue then ["  bool ok = reply.ok;", "  if (ok == reply.refused) return 1;"] else []) ++
    ["  printf(\"%\" PRIu64 \"\\n%d\\n\", elapsed, (int)ok);"]
  let showValue := fun (ty : Core.Ty) (x : String) (checkRefusal : Bool) =>
    if let some shape := objects[ty]? then
      -- A live product publishes its fields. Padding can be uninitialized.
      let capture := Core.Native.Object.transfer (layout.labels ty) false shape "image" x
      let withheld := if !checkRefusal then "" else
        "if (!ok) { memset(image, 0xa5, sizeof image); " ++
        s!"puts(memcmp(&{x}, image, sizeof image) ? \"overwritten\" : \"untouched\");" ++ " } else "
      "  { " ++ s!"uint8_t image[sizeof {x}] = " ++ "{0}; " ++ withheld ++
        "{ " ++ capture ++ " dump(image, sizeof image); } }"
    else write x
  let showField := fun (l : Core.Native.HostABI.Lane) =>
    let x := if byValue then "reply." ++ l.name else l.name
    if l.carrier.isWindow then
      let address := match windows[l.index]? with
        | some w => s!"(const uint8_t*)&data{w.input} + {w.start}, {w.count}, {w.bytes}"
        | none => "NULL, 0, 0"
      s!"  window({x}.data, {x}.len, {address}, {if byValue then "true" else "ok"});"
    else showValue l.carrier x (!byValue)
  let results := if byValue then
      ["  if (ok) {"] ++ plan.lanes.map showField ++ ["  } else {"] ++ plan.errors.map showField ++ ["  }"]
    else plan.lanes.map showField
  let edits := abi.edits.map fun (s,i) => showValue s.ty s!"in{i}" false
  String.intercalate "\n" (declarations ++ call ++ results ++ edits ++ arguments.flatMap (·.observe) ++ ["}",""])

end Vive.Compiler.HostCall
