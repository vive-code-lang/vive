-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Entry
import Vive.Compiler.Service.Prepared
import Vive.Core.Native

namespace Vive.Compiler.Service

def prepare (graph : Core.Checked) (trusted : List String := []) (options : Core.Optimizer.Options := {})
    (name := "main") : Frontend.Result Prepared := do
  let (root,grants) ← entry graph name
  Core.checkNativeOrigins graph trusted
  let l ← Core.Native.Lowering.prepare graph name "vv_" true (options := options) (reportBanks := true)
  return ⟨root,grants,l⟩

def Prepared.render (request : Prepared) : Frontend.Result C.TranslationUnit := do
  let ⟨root,grants,l⟩ := request
  let name := root.decl.name
  let providers ← Core.Native.checkForeignSymbols l "main"
  let libs := Std.Native.link grants l.protocolOps
  let args := root.decl.args.zipIdx
  let count := args.length
  let mask := fun ok => if args.isEmpty then "0" else
    root.decl.withHostExit ok count fun live =>
      String.intercalate ", " (args.map fun (s,_) => if live s then "1" else "0")
  let bankArgs := if args.isEmpty then "NULL" else "(struct vive_row *[]){" ++ String.intercalate ", " (args.map fun (_,i) => s!"&rows[{i}]") ++ "}"
  let arguments := String.intercalate ", " ((if l.frames.banked name then [bankArgs] else []) ++ args.map fun (_,i) => s!"&slot{i}")
  let function := l.toModule.symbol name
  let success := if l.faulty.contains name then "status > 0" else "status"
  let report := if libs.reported.isEmpty then [s!"    vv_rt_report(ok, rows, {count}, mask);"] else
    [s!"    vv_rt_report_rows(ok, rows, {count}, mask);"] ++
    libs.reported.map (fun lib => s!"    vv_rt_{lib.name}_report();") ++ ["    puts(\"}\");"]
  let dispose := l.frames.dispose name "rows" 0 count
  let main := ["int main(int argc, char **argv) {",
    "    if (!vv_rt_config(argc, argv)) return 2;"] ++
    (if l.entryFP then ["    if (!vv_ieee_admitted()) return 2;"] else []) ++
    (libs.init grants).map ("    " ++ ·) ++ args.map (fun (s,i) => s!"    {l.layout.ctype s.ty} slot{i} = " ++ "{0};") ++
    [s!"    struct vive_row rows[{max 1 count}]" ++ " = {0};",s!"    vv_rt_init(rows, {count});",
     s!"    int status = {function}({arguments});"] ++
    (if l.faulty.contains name then ["    if (status < 0) {"] ++ dispose ++ ["        return 2;", "    }"] else []) ++
    [s!"    bool ok = {success};", "#if VIVE_OBSERVE",
     "    static const unsigned char yes[] = {" ++ mask true ++ "};",
     "    static const unsigned char no[] = {" ++ mask false ++ "};",
     "    const unsigned char *mask = ok ? yes : no;"] ++
    (args.filterMap fun (s,i) => if s.ty == .word then some s!"    rows[{i}].v.word = slot{i};" else none) ++
    [s!"    vv_rt_collect_receipts(rows, {count});"] ++ report ++ ["#endif"] ++ dispose ++ ["#if VIVE_OBSERVE","    return 0;","#else","    return ok ? 0 : 1;","#endif","}"]
  let includes := ["#include \"runtime.h\""] ++
    (if libs.reported.isEmpty then [] else ["#include <stdio.h>"]) ++
    (if Core.Native.Mask.required l.graph then ["#include <pthread.h>"] else []) ++
    libs.linked.map (fun lib => s!"#include \"{lib.name}.h\"") ++
    (if l.frames.runtime || !l.layout.types.all Core.Ty.isScalar then ["#include \"vive_service.h\""] else []) ++
    [l.layout.exportHeader l.fpEnvironment false]
  let unit ← l.render (some ⟨name,.program⟩) (wrappers := [String.intercalate "\n" main])
  return {unit with declarations := includes ++ unit.declarations ++ Core.Native.foreignPrototypes providers}

def executable (graph : Core.Checked) (trusted : List String := []) (options : Core.Optimizer.Options := {})
    (name := "main") : Frontend.Result C.TranslationUnit := do
  (← prepare graph trusted options name).render

end Vive.Compiler.Service
