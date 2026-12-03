-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Identifier

/-! A native value wrapper receives results in initially vacant parameter
slots. Both the public prototype and the writes on return use the same
ordered list of lanes. -/
namespace Vive.Core.Native.HostABI

structure Lane where
  formal : Slot
  index : Nat
  name : String

def Lane.carrier (lane : Lane) : Ty :=
  if lane.formal.ty == .boolean then .word else lane.formal.ty

structure Publication where
  resultType : Option String
  lanes : List Lane

namespace Publication

def ofSlots (symbol : String) (byValue : Bool) (outputs : List (Slot × Nat)) : Publication :=
  let single := outputs.length == 1
  let lanes := outputs.zipIdx.map fun ((s,index),i) =>
    let name := if byValue then
        if Identifier.valid s.name then "out_" ++ s.name else "out" ++ toString i
      else if single then "result" else "result" ++ toString i
    Lane.mk s index name
  ⟨if byValue then some ("struct " ++ symbol ++ "_result") else none, lanes⟩

def pointers (p : Publication) := if p.resultType.isSome then [] else p.lanes
def fields (p : Publication) := if p.resultType.isSome then p.lanes else []

inductive ResultExpr where
  | flag (ok : Bool)
  | zero (ty : String)
  | initialized (ty : String) (fields : List Lane)

structure Reply where
  stores : List Lane
  result : ResultExpr

def reply (p : Publication) (ok : Bool) : Reply :=
  match p.resultType with
  | none => ⟨if ok then p.lanes else [], .flag ok⟩
  | some t => ⟨[], if ok then .initialized t p.lanes else .zero t⟩

def ResultExpr.render : ResultExpr → String
  | .flag ok => toString ok
  | .zero t => "(" ++ t ++ "){0}"
  | .initialized t lanes =>
    let fields := lanes.map fun l => "." ++ l.name ++ " = x" ++ toString l.index
    "(" ++ t ++ "){ " ++ String.intercalate ", " (".ok = true" :: fields) ++ " }"

def decline (p : Publication) := (p.reply false).result.render

/-- A fault-capable worker returns -1 on fault, 0 on refusal and 1 on
success. A persistent store additionally processes that status. -/
inductive Status where
  | flag | code | store

def Status.of (mayFault persistent : Bool) : Status :=
  if mayFault then (if persistent then .store else .code) else .flag

def Status.failed (s : Status) (call : String) := match s with
  | .flag => "!" ++ call
  | .code => call ++ " != 1"
  | .store => "!vv_slot_state_result(state, " ++ call ++ ")"

def finish (p : Publication) (test : Status) (call : String) (protect banked : Bool)
    (dispose : List String) : String :=
  let failed := test.failed call
  let failure := p.decline
  let transfer := p.reply true
  let success := transfer.result.render
  let stores := transfer.stores.map fun l => "  *" ++ l.name ++ " = x" ++ toString l.index ++ ";"
  if protect then
    let publish := if p.resultType.isSome then [] else ["  if (ok) {"] ++ stores.map ("  " ++ ·) ++ ["  }"]
    String.intercalate "\n" (["  int prior;", "  if (pthread_setcancelstate(PTHREAD_CANCEL_DISABLE, &prior)) return " ++ failure ++ ";",
      "  bool ok = !(" ++ failed ++ ");"] ++ dispose ++ publish ++
      ["  if (pthread_setcancelstate(prior, NULL)) abort();",
       "  return " ++ (if p.resultType.isSome then "ok ? " ++ success ++ " : " ++ failure else "ok") ++ ";", "}"])
  else if banked then String.intercalate "\n" (["  bool ok = !(" ++ failed ++ ");"] ++ dispose ++
    ["  if (!ok) return " ++ failure ++ ";"] ++ stores ++ ["  return " ++ success ++ ";","}"])
  else "  if (" ++ failed ++ ") return " ++ failure ++ ";\n" ++ String.intercalate "\n" stores ++ "\n  return " ++ success ++ ";\n}"

end Publication
end Vive.Core.Native.HostABI
