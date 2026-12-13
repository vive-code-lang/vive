-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Tables
import Vive.Core.HostEntry
import Vive.Core.HostEntry.Carrier
import Vive.Identifier
import Vive.Core.Native.Mask

/-! The prototype and both return branches share the checked result slots. -/
namespace Vive.Core.Native.HostABI

structure Lane where
  formal : Slot
  index : Nat
  name : String
  rank : Nat

def Lane.carrier (lane : Lane) : Ty :=
  lane.formal.ty.hostResultCarrier

structure Publication where
  resultType : Option String
  lanes : List Lane
  errors : List Lane

namespace Publication

/-- Struct members follow success order then any additional refusal roles.
    A shared slot has one name and one position on both exits. -/
def ofSlots (symbol : String) (byValue : Bool) (roles : HostResults) : Publication :=
  let count := roles.yes.length
  let lane := fun (s : Slot) (index i : Nat) =>
    let name := if byValue then
        if Identifier.valid s.name then "out_" ++ s.name else "out" ++ toString i
      else if count == 1 then "result" else "result" ++ toString i
    Lane.mk s index name i
  let lanes := roles.yes.zipIdx.map fun ((s,index),i) => lane s index i
  let errors := if byValue && !roles.no.isEmpty then
      let ranks := Analysis.Indexed.toMap roles.yes fun i (_,index) => (index,i)
      roles.no.zipIdx.map fun ((s,index),i) => lane s index (ranks.getD index (count+i))
    else []
  ⟨if byValue then some ("struct " ++ symbol ++ "_result") else none, lanes, errors⟩

def pointers (p : Publication) := if p.resultType.isSome then [] else p.lanes
def fields (p : Publication) : List Lane :=
  if p.resultType.isNone then [] else if p.errors.isEmpty then p.lanes else
    let count := p.lanes.length
    p.lanes ++ p.errors.filter (·.rank >= count)

def members (p : Publication) (carrier : Ty → String) :=
  (if p.errors.isEmpty then [] else [("refused","bool")]) ++
    p.fields.map fun l => (l.name,carrier l.carrier)

inductive ResultExpr where
  | flag (ok : Bool)
  | zero (ty : String)
  | initialized (ty : String) (ok : Bool) (fields : List Lane)

structure Reply where
  stores : List Lane
  result : ResultExpr

def abort (p : Publication) : Reply :=
  ⟨[], p.resultType.elim (.flag false) .zero⟩

def reply (p : Publication) (ok : Bool) : Reply :=
  match p.resultType with
  | none => ⟨if ok then p.lanes else [], .flag ok⟩
  | some t => ⟨[], if ok then .initialized t true p.lanes else
      if p.errors.isEmpty then .zero t else .initialized t false p.errors⟩

def ResultExpr.render : ResultExpr → String
  | .flag ok => toString ok
  | .zero t => "(" ++ t ++ "){0}"
  | .initialized t ok lanes =>
    let status := if ok then ".ok = true" else ".refused = true"
    -- Designated initializers in C++ follow member order.
    let lanes := if ok then lanes else lanes.mergeSort (fun a b => a.rank <= b.rank)
    let fields := lanes.map fun l => "." ++ l.name ++ " = x" ++ toString l.index
    "(" ++ t ++ "){ " ++ String.intercalate ", " (status :: fields) ++ " }"

def decline (p : Publication) := p.abort.result.render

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

private def invoke (p : Publication) (test : Status) (call : String) :=
  if !p.errors.isEmpty && (test matches .code) then
    "  int state_status = " ++ call ++ ";\n  bool ok = state_status == 1;"
  else "  bool ok = !(" ++ test.failed call ++ ");"

private def failure (p : Publication) (test : Status) :=
  let no := (p.reply false).result.render
  if p.errors.isEmpty || (test matches .flag) then no
  else "state_status == 0 ? " ++ no ++ " : " ++ p.decline

def writes (p : Publication) := (p.reply true).stores.map fun l =>
  "  *" ++ l.name ++ " = x" ++ toString l.index ++ ";"

def region (p : Publication) (test : Status) (call : String) (dispose : List String)
    (take : List String := []) : Mask.Region where
  prepare := take
  invoke := p.invoke test call
  retire := dispose
  publish := match p.resultType with
    | none => ["  if (ok) {"] ++ p.writes.map ("  " ++ ·) ++ ["  }"]
    | some ty => ["  " ++ ty ++ " reply = ok ? " ++ (p.reply true).result.render ++ " : " ++ p.failure test ++ ";"]

def guard (p : Publication) (test : Status) (call : String) (dispose : List String)
    (take : List String := []) :=
  Mask.parent p.decline (if p.resultType.isSome then "reply" else "ok") (p.region test call dispose take)

def finish (p : Publication) (test : Status) (call : String) (protect banked : Bool)
    (dispose : List String) (take : List String := []) : String :=
  let failed := test.failed call
  let failure := p.failure test
  let transfer := p.reply true
  let success := transfer.result.render
  let stores := p.writes
  if protect then Mask.render (p.guard test call dispose take) ++ "\n}"
  else if banked || !dispose.isEmpty || (!p.errors.isEmpty && (test matches .code)) then
    String.intercalate "\n" (take ++ [p.invoke test call] ++ dispose ++
    ["  if (!ok) return " ++ failure ++ ";"] ++ stores ++ ["  return " ++ success ++ ";","}"])
  else String.join (take.map (· ++ "\n")) ++ "  if (" ++ failed ++ ") return " ++ failure ++ ";\n" ++
    String.intercalate "\n" stores ++ "\n  return " ++ success ++ ";\n}"

end Publication
end Vive.Core.Native.HostABI
