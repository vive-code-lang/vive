-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service
import Vive.Values.Native

namespace Vive.Compiler.Service

def executable (graph : Values.Checked) : Frontend.Result C.TranslationUnit := do
  let (root,grants) ← entry graph
  Values.checkForeignOrigins graph []
  let l ← Values.Native.Lowering.prepare graph "main" "vv_" true
  let unit ← l.render
  let ops := l.graph.procs.flatMap fun q => q.code.toList.filterMap fun
    | .step (.protocol op) .. => some op
    | _ => none
  let libs := Std.Native.link grants ops
  let args := root.decl.args.zipIdx
  let count := args.length
  let mask := fun ok => if args.isEmpty then "0" else String.intercalate ", " (args.map fun (s,_) =>
    if root.decl.liveOnExit ok s then "1" else "0")
  let bankArgs := if args.isEmpty then "NULL" else "(struct vive_row *[]){" ++ String.intercalate ", " (args.map fun (_,i) => s!"&rows[{i}]") ++ "}"
  let arguments := String.intercalate ", " ((if l.frames.banked "main" then [bankArgs] else []) ++ args.map fun (_,i) => s!"&slot{i}")
  let function := Values.Native.procName l.layout.namePrefix l.names "main"
  let success := if l.faulty.contains "main" then "status > 0" else "status"
  let report := if libs.reported.isEmpty then [s!"    vive_report(ok, rows, {count}, mask);"] else
    [s!"    vive_report_rows(ok, rows, {count}, mask);"] ++
    libs.reported.map (fun lib => s!"    vive_{lib.name}_report();") ++ ["    puts(\"}\");"]
  let dispose := l.frames.dispose "main" "rows" 0 count
  let main := ["int main(int argc, char **argv) {",
    "    if (!vive_config(argc, argv)) return 2;"] ++
    (if l.ieee then ["    if (!vv_ieee_admitted()) return 2;"] else []) ++
    (libs.init grants).map ("    " ++ ·) ++ args.map (fun (s,i) => s!"    {l.layout.ctype s.ty} slot{i} = " ++ "{0};") ++
    [s!"    struct vive_row rows[{max 1 count}]" ++ " = {0};",s!"    vive_init(rows, {count});",
     s!"    int status = {function}({arguments});"] ++
    (if l.faulty.contains "main" then ["    if (status < 0) {"] ++ dispose ++ ["        return 2;", "    }"] else []) ++
    [s!"    bool ok = {success};", "#if VIVE_OBSERVE",
     "    static const unsigned char yes[] = {" ++ mask true ++ "};",
     "    static const unsigned char no[] = {" ++ mask false ++ "};",
     "    const unsigned char *mask = ok ? yes : no;"] ++
    (args.filterMap fun (s,i) => if s.ty == .word then some s!"    rows[{i}].v.word = slot{i};" else none) ++
    [s!"    vive_collect_receipts(rows, {count});"] ++ report ++ ["#endif"] ++ dispose ++ ["#if VIVE_OBSERVE","    return 0;","#else","    return ok ? 0 : 1;","#endif","}"]
  let includes := ["#include \"runtime.h\"","#include <stdio.h>","#include <pthread.h>"] ++
    libs.linked.map (fun lib => s!"#include \"{lib.name}.h\"") ++
    ["#include \"service-values.h\"", Values.Native.exportHeader l.ieee]
  return ⟨includes ++ unit.declarations, unit.definitions ++ [String.intercalate "\n" main]⟩

end Vive.Compiler.Service
