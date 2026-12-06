-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Identifier
import Vive.Core.Native.Mask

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
  | .store => "(state_status = " ++ call ++ ") != 1"

def writes (p : Publication) := (p.reply true).stores.map fun l =>
  "  *" ++ l.name ++ " = x" ++ toString l.index ++ ";"

def region (p : Publication) (test : Status) (call : String) (dispose : List String)
    (take : List String := []) : Mask.Region where
  prepare := take
  invoke := "  bool ok = !(" ++ test.failed call ++ ");"
  retire := dispose
  publish := match p.resultType with
    | none => ["  if (ok) {"] ++ p.writes.map ("  " ++ ·) ++ ["  }"]
    | some ty => ["  " ++ ty ++ " reply = ok ? " ++ (p.reply true).result.render ++ " : " ++ p.decline ++ ";"]

def guard (p : Publication) (test : Status) (call : String) (dispose : List String)
    (take : List String := []) :=
  Mask.parent p.decline (if p.resultType.isSome then "reply" else "ok") (p.region test call dispose take)

def finish (p : Publication) (test : Status) (call : String) (protect banked : Bool)
    (dispose : List String) (take : List String := []) : String :=
  let failed := test.failed call
  let failure := p.decline
  let transfer := p.reply true
  let success := transfer.result.render
  let stores := p.writes
  if protect then Mask.render (p.guard test call dispose take) ++ "\n}"
  else if banked || !dispose.isEmpty then String.intercalate "\n" (take ++ ["  bool ok = !(" ++ failed ++ ");"] ++ dispose ++
    ["  if (!ok) return " ++ failure ++ ";"] ++ stores ++ ["  return " ++ success ++ ";","}"])
  else String.join (take.map (· ++ "\n")) ++ "  if (" ++ failed ++ ") return " ++ failure ++ ";\n" ++
    String.intercalate "\n" stores ++ "\n  return " ++ success ++ ";\n}"

end Publication
end Vive.Core.Native.HostABI
