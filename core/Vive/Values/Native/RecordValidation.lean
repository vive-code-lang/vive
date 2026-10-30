import Vive.Values.Native.Instructions
import Vive.Values.Optimize.RecordValidation

namespace Vive.Values.Native

/-- A native worker can expose changes to word parameters on either exit.
    Parameters already passed by value have no caller-visible storage. -/
def Emitter.recordWords (e : Emitter) : List Nat :=
  e.proc.decl.args.zipIdx.filterMap fun (s,i) =>
    if s.ty == .word && !e.valueInputs.contains i then some i else none

/-- Evaluate all published words before changing any caller-visible slot.
    Unchanged words need no read or write, including vacant outputs. -/
private def Emitter.recordReturn (e : Emitter) (words : List Nat) (exit : TerminalWords.Exit) : String :=
  let writes := (words.zip exit.words).filter fun (i,a) => a != .reg i
  let values := writes.map fun (i,a) => s!"const uint64_t value_{i} = {e.arg a};"
  let stores := writes.map fun (i,_) => s!"{e.place i} = value_{i};"
  "{ " ++ String.intercalate " " (values ++ stores ++ [s!"return {exit.ok};"]) ++ " }"

def recordScalar (pc : Nat) := Instructions.label pc ++ "_record_scalar"

private def Emitter.recordOp (e : Emitter) : RecordValidation.RowOp → String
  | .copy dst a => s!"{e.place dst} = {e.arg a};"
  | .binary op dst a b =>
    let value := Instructions.binExpr e.layout.namePrefix op (e.arg a) (e.arg b)
    s!"{e.place dst} = {value};"
  | .read dst _ offset layout _ =>
    String.intercalate "\n" (["{"] ++ readElement layout s!"row + UINT64_C({offset})" ++
      [s!"{e.place dst} = value;","}"])

/-- Ordinary record validation on native byte views. The upper length bound
    establishes the same machine-word arithmetic as the Rust slice proof. -/
def Emitter.recordGate (e : Emitter) (words : List Nat) (plan : RecordValidation.Plan) : String :=
  let pos := e.arg (.reg plan.cursor)
  let limit := e.arg plan.limit
  let view := e.place plan.view
  let extent := s!"UINT64_C({plan.extent})"
  let stride := s!"UINT64_C({plan.stride})"
  let publish := e.recordReturn words
  let lines := match plan.action with
    | .validate complete short =>
      let general := s!"tail >= {extent} && ((distance - 1) / {stride}) * {stride} <= tail - {extent}"
      let test := if plan.extent ≤ plan.stride then
        let last := s!"(distance % {stride})"
        let fits := if plan.extent == plan.stride then s!"{last} == 0" else s!"({last} == 0 || {last} >= {extent})"
        s!"limit == bytes ? {fits} : ({general})"
        else general
      [s!"if (pos >= limit) {publish complete}", "const uint64_t distance = limit - pos;",
       "const uint64_t tail = pos <= bytes ? bytes - pos : 0;",s!"if ({test}) {publish complete}"] ++
       short.toList.map publish
    | .replay completion short row =>
      let complete := completion.stable?
      -- Capture the checked row start before its cursor advances. Every
      -- emitted load uses an offset within this row's certified extent.
      let advance := String.intercalate "\n" (
        ["{",s!"const uint8_t *row = {view}.data + (size_t)(pos + skip);",
          s!"{e.place plan.cursor} = pos + skip;"] ++ row.liveOps.map e.recordOp ++ ["}"])
      let skip := match complete,short with
        | some done,_ => [s!"const uint64_t skip = (tail - {extent}) / {stride} * {stride};",
            s!"if (limit - pos <= skip + {stride}) {publish done}",(short.map publish).getD advance]
        | none,some fail => [s!"const uint64_t skip = (limit - 1 - pos) / {stride} * {stride};",
            s!"if (skip > tail - {extent}) {publish fail}",advance]
        | none,none => ["const uint64_t visit = limit - 1 - pos;",s!"const uint64_t room = tail - {extent};",
            "const uint64_t last = visit < room ? visit : room;",s!"const uint64_t skip = last / {stride} * {stride};",advance]
      ["if (pos < limit) {", "const uint64_t tail = pos <= bytes ? bytes - pos : 0;",
       s!"if (tail >= {extent})" ++ " {"] ++ skip ++
       [(short.map publish).elim "}" (fun ret => "} else " ++ ret),
        (complete.map publish).elim "}" (fun ret => "} else " ++ ret)]
  String.intercalate "\n" (["{",s!"const uint64_t bytes = {view}.len;",
    "if (bytes <= INT64_MAX) {",s!"const uint64_t pos = {pos}, limit = {limit};"] ++ lines ++ ["}","}",""])

end Vive.Values.Native
