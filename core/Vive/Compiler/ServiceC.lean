-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service
import Vive.Native
import Vive.Values.Native
import Vive.Values.Native.FrameWorkers

namespace Vive.Compiler.Service

def executable (graph : Values.Checked) : Frontend.Result C.TranslationUnit := do
  let (root,grants) ← entry graph
  Values.checkForeignOrigins graph []
  let names := graph.procs.map (·.decl.name)
  let layout ← Values.Native.Layout.make graph (graph.procs.flatMap (·.decl.slots.map (·.ty)))
  let layout := {layout with banks := true}
  let (widths,_,ieee) ← Values.Native.exportUses graph
  let inputPlan := Values.Native.inputPlan graph
  let faulty ← graph.faultingProcs
  let workers ← Values.Native.emitFrameWorkers graph layout names faulty ieee inputPlan
  let ops := graph.procs.flatMap fun q => q.code.toList.filterMap fun
    | .step (.protocol op) .. => some op
    | _ => none
  let libs := Std.Native.link grants ops
  let args := root.decl.args.zipIdx
  let count := args.length
  let mask := fun ok => if args.isEmpty then "0" else String.intercalate ", " (args.map fun (s,_) =>
    if root.decl.liveOnExit ok s then "1" else "0")
  let bankArgs := if args.isEmpty then "NULL" else "(struct vive_row *[]){" ++ String.intercalate ", " (args.map fun (_,i) => s!"&rows[{i}]") ++ "}"
  let arguments := String.intercalate ", " (bankArgs :: args.map fun (_,i) => s!"&slot{i}")
  let function := Values.Native.procName layout.namePrefix names "main"
  let success := if faulty.contains "main" then "status > 0" else "status"
  let main := ["int main(int argc, char **argv) {",
    "    if (!vive_config(argc, argv)) return 2;"] ++
    (if ieee then ["    if (!vv_ieee_admitted()) return 2;"] else []) ++
    (libs.init grants).map ("    " ++ ·) ++ args.map (fun (s,i) => s!"    {layout.ctype s.ty} slot{i} = " ++ "{0};") ++
    [s!"    struct vive_row rows[{max 1 count}]" ++ " = {0};",s!"    vive_init(rows, {count});",
     s!"    int status = {function}({arguments});"] ++
    (if faulty.contains "main" then ["    if (status < 0) return 2;"] else []) ++
    [s!"    bool ok = {success};", "#if VIVE_OBSERVE",
     "    static const unsigned char yes[] = {" ++ mask true ++ "};",
     "    static const unsigned char no[] = {" ++ mask false ++ "};",
     "    const unsigned char *mask = ok ? yes : no;"] ++
    (args.filterMap fun (s,i) => if s.ty == .word then some s!"    rows[{i}].v.word = slot{i};" else none) ++
    [s!"    vive_collect_receipts(rows, {count});"] ++ Vive.Native.observation libs count ++ [s!"    vive_dispose(rows, {count});","    return 0;","#else",s!"    vive_dispose(rows, {count});","    return ok ? 0 : 1;","#endif","}"]
  let includes := ["#include \"runtime.h\"","#include <stdio.h>","#include <pthread.h>"] ++
    libs.linked.map (fun lib => s!"#include \"{lib.name}.h\"") ++
    ["#define VV_MALLOC(n) (vive_heap_enabled() ? malloc(n) : NULL)",
     "#define VV_CALLOC(n,s) (vive_heap_enabled() ? calloc(n,s) : NULL)",
     "#define VV_REALLOC(p,n) (vive_heap_enabled() ? realloc(p,n) : NULL)", "#if VIVE_OBSERVE\n#define VV_OBSERVE_OWNERS 1\n#endif",
     "#include \"frame-values.h\"", Values.Native.exportHeader ieee]
  return ⟨includes ++ [← layout.emit graph] ++ widths.map (C.signedHelper layout.namePrefix),
          workers ++ [String.intercalate "\n" main]⟩

end Vive.Compiler.Service
