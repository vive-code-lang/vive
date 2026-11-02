-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Native.Lowering

namespace Vive.Compiler.RowAdapter

/-- Adapt a trusted row slice to a lowered worker. The caller owns the rows
    and supplies exactly the live words and owners of the declared entry. -/
def unit (program : Vive.Core.Checked) (name symbol : String) (freshBanks : Bool) : Except String String := do
  let graph ← program.reachable name
  let l ← Core.Native.Lowering.prepare graph name ("vv_" ++ symbol ++ "_") true freshBanks
  let q ← program.entry name
  unless q.decl.args.all (fun s => s.ty == .word || s.ty == .owner) && !l.faulty.contains name do
    throw "row entry requires word or owner arguments and ordinary exits"
  let unit ← l.render
  let args := q.decl.args.zipIdx
  let locals := args.map fun (s,i) =>
    let initial := if !s.live then "{0}" else if s.ty == .owner then s!"take_owner(&rows[{i}])" else s!"words[{i}]"
    s!"  {l.layout.ctype s.ty} a{i} = {initial};"
  let rows := "(struct vive_row *[]){" ++ String.intercalate ", " (args.map fun (_,i) => s!"&rows[{i}]") ++ "}"
  let banks := if !l.frames.banked name then [] else [if args.isEmpty then "NULL" else rows]
  let values := l.inputs[name]?.getD []
  let actuals := args.map fun (_,i) => (if values.contains i then "" else "&") ++ s!"a{i}"
  let target := Core.Native.procName l.layout.namePrefix l.names name
  let invoke := s!"  bool ok = {target}(" ++ String.intercalate ", " (banks ++ actuals) ++ ");"
  let outputs := args.filterMap fun (s,i) =>
    let yes := q.decl.liveOnExit true s
    let no := q.decl.liveOnExit false s
    let assign := if s.ty == .owner then s!"put_owner(&rows[{i}], a{i});" else s!"words[{i}] = a{i};"
    if !yes && !no then none else some ("  " ++ (if yes && no then "" else if yes then "if (ok) " else "if (!ok) ") ++ assign)
  let wrapper := C.function ("static bool " ++ symbol ++ "(struct vive_row *rows, uint64_t *words)")
    ((locals ++ [invoke] ++ outputs ++ ["  return ok;"]).map C.Statement.text)
  return {unit with definitions := unit.definitions ++ [wrapper]}.render

def header := String.intercalate "\n" [
  "#include \"vive_service.h\"",
  "static vv_owner take_owner(struct vive_row *r) {",
  "  vv_owner o = {.data = r->v.owner.cells, .len = r->v.owner.length};",
  "#if VIVE_OBSERVE", "  o.issued = true; o.bank = r->bank; o.epoch = r->v.owner.epoch;", "#endif",
  "  r->v.word = 0;", "  return o;", "}",
  "static void put_owner(struct vive_row *r, vv_owner o) {", "  r->v.owner.cells = o.data; r->v.owner.length = o.len;",
  "#if VIVE_OBSERVE", "  r->v.owner.epoch = o.epoch;", "#endif", "}"]

end Vive.Compiler.RowAdapter
