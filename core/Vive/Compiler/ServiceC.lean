-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service
import Vive.Core.Native

namespace Vive.Compiler.Service

/-- The public entry and grants used by the wrapper, and the exact
workers selected for rendering. -/
structure Prepared where
  root : Core.CheckedProc
  grants : Runtime.Service.Grants
  lowering : Core.Native.Lowering

def prepare (graph : Core.Checked) (trusted : List String := []) (options : Core.Optimizer.Options := {}) : Frontend.Result Prepared := do
  let (root,grants) ← entry graph
  Core.checkForeignOrigins graph trusted
  Core.checkNativeOrigins graph trusted
  let l ← Core.Native.Lowering.prepare graph "main" "vv_" true (options := options) (reportBanks := true)
  return ⟨root,grants,l⟩

def Prepared.render (request : Prepared) : Frontend.Result C.TranslationUnit := do
  let ⟨root,grants,l⟩ := request
  let libs := Std.Native.link grants l.protocolOps
  let args := root.decl.args.zipIdx
  let count := args.length
  let mask := fun ok => if args.isEmpty then "0" else String.intercalate ", " (args.map fun (s,_) =>
    if root.decl.liveOnExit ok s then "1" else "0")
  let bankArgs := if args.isEmpty then "NULL" else "(struct vive_row *[]){" ++ String.intercalate ", " (args.map fun (_,i) => s!"&rows[{i}]") ++ "}"
  let arguments := String.intercalate ", " ((if l.frames.banked "main" then [bankArgs] else []) ++ args.map fun (_,i) => s!"&slot{i}")
  let function := l.toModule.symbol "main"
  let success := if l.faulty.contains "main" then "status > 0" else "status"
  let report := if libs.reported.isEmpty then [s!"    vive_report(ok, rows, {count}, mask);"] else
    [s!"    vive_report_rows(ok, rows, {count}, mask);"] ++
    libs.reported.map (fun lib => s!"    vive_{lib.name}_report();") ++ ["    puts(\"}\");"]
  let dispose := l.frames.dispose "main" "rows" 0 count
  let main := ["int main(int argc, char **argv) {",
    "    if (!vive_config(argc, argv)) return 2;"] ++
    (if l.fpEnvironment then ["    if (!vv_ieee_admitted()) return 2;"] else []) ++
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
    ["#include \"vive_service.h\"", Core.Native.exportHeader l.fpEnvironment]
  let unit ← l.render (wrappers := [String.intercalate "\n" main])
  return {unit with declarations := includes ++ unit.declarations}

def executable (graph : Core.Checked) (trusted : List String := []) (options : Core.Optimizer.Options := {}) : Frontend.Result C.TranslationUnit := do
  (← prepare graph trusted options).render

end Vive.Compiler.Service
