-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Rust.ABI
import Vive.Core.Optimize.RecordValidation

/-! Render checked record extents and reconstruct the observable last row. -/
namespace Vive.Core.Rust

/-- A record can contain padding, overlap its successor, or end at the last
    field before its padding. The bound and the slice length are independent. -/
private def validateExtent (plan : RecordValidation.Plan) (fn : Function)
    (complete : TerminalWords.Exit) (short : Option TerminalWords.Exit) : String :=
  let pos := s!"v{plan.cursor}"
  let limit := arg plan.limit
  let yes := fn.returnExit complete
  let general := String.intercalate "\n" [
    s!"let tail = bytes.saturating_sub({pos});",
    s!"let fitted = if tail < {plan.extent}" ++ " { 0 } else { " ++
      s!"1 + (tail - {plan.extent}) / {plan.stride}" ++ " };",
    s!"distance.div_ceil({plan.stride}) <= fitted"]
  let test := if plan.extent ≤ plan.stride then
    let last := if plan.extent == plan.stride then "last == 0" else s!"last == 0 || last >= {plan.extent}"
    s!"if {limit} == bytes" ++ " {\n" ++ s!"let last = distance % {plan.stride};\n{last}" ++
      "\n} else {\n" ++ general ++ "\n}"
    else "{\n" ++ general ++ "\n}"
  String.intercalate "\n" [
    s!"if {pos} >= {limit}" ++ " { " ++ yes ++ " }", s!"let distance = {limit} - {pos};",
    s!"let bytes = v{plan.view}.len() as u64;", "let complete = " ++ test ++ ";",
    "if complete { " ++ yes ++ " }", (short.map fn.returnExit).getD ""]

private def recordOp : RecordValidation.RowOp → String
  | .copy dst a => s!"v{dst} = {arg a};"
  | .binary fn dst a b => s!"v{dst} = {binary fn a b};"
  | .read dst _ offset layout _ =>
    let b := s!"let b: &[u8; {layout.bytes}] = row[{offset}..{offset+layout.bytes}].try_into().unwrap();"
    "{ " ++ b ++ s!" v{dst} = {decoded layout};" ++ " }"

private def finishRow (plan : RecordValidation.Plan) (row : RecordValidation.FittedRow plan.cursor plan.extent)
    (fn : Function) (exit : TerminalWords.Exit) : String :=
  let ops := row.forWords (RecordReplay.registers exit.words)
  let borrow := if ops.any (fun | .read .. => true | _ => false) then
    [s!"let row = &v{plan.view}[start..start + {plan.extent}];"] else []
  String.intercalate "\n" ([s!"let start = (v{plan.cursor} + skip) as usize;"] ++ borrow ++
    [s!"v{plan.cursor} = start as u64;"] ++ ops.map recordOp ++ [fn.returnExit exit])

/-- If the last visited row fits, return its live operands directly. A short
    view enters the original row code with all its observable scratch words. -/
private def returnLastRow (plan : RecordValidation.Plan) (row : RecordValidation.FittedRow plan.cursor plan.extent)
    (fn : Function) (finish : TerminalWords.Exit) (short : Option TerminalWords.Exit) : String :=
  let pos := s!"v{plan.cursor}"
  let limit := arg plan.limit
  let minimum := if short.isNone then plan.extent + plan.stride else plan.extent
  let room := s!"(tail - {plan.extent})"
  let refuse := short.map fn.returnExit
  let fallback := refuse.getD s!"{pos} += {room} / {plan.stride} * {plan.stride};"
  String.intercalate "\n" [
    s!"if {pos} < {limit}" ++ " {",s!"let tail = (v{plan.view}.len() as u64).saturating_sub({pos});",
    s!"if tail >= {minimum}" ++ " {",
    s!"let skip = ({limit} - 1 - {pos}) / {plan.stride} * {plan.stride};",
    s!"if skip <= {room}" ++ " {",finishRow plan row fn finish,"}",fallback,
    refuse.elim "}" (fun exit => "} else { " ++ exit ++ " }"),
    "} else { " ++ fn.returnExit finish ++ " }",""]

/-- When the state after one full row depends only on its cursor and
    unchanged words, replay the last fitted row to reconstruct that state.
    A partial row then takes its original checked edge. -/
def recordValidation (plan : RecordValidation.Plan) (fn : Function) : String :=
  match plan.action with
  | .validate complete short => validateExtent plan fn complete short
  | .replay (.afterRow exit) short row => returnLastRow plan row fn exit short
  | .replay completion short _ =>
    let complete := completion.stable?
    let pos := s!"v{plan.cursor}"
    let limit := arg plan.limit
    let finish := complete.map fn.returnExit
    let refuse := short.map fn.returnExit
    -- With two observable exits, skipping pays only once two fitted rows exist.
    let minimum := if complete.isNone && short.isNone then plan.extent + plan.stride else plan.extent
    let visit := s!"({limit} - 1 - {pos})"
    let room := s!"(tail - {plan.extent})"
    let round (n : String) := s!"{n} / {plan.stride} * {plan.stride}"
    let advance := s!"{pos} += skip;"
    let skip := match finish,refuse with
      | some done,_ => [s!"let skip = {round room};",
          s!"if {limit} - {pos} <= skip + {plan.stride}" ++ " { " ++ done ++ " }",refuse.getD advance]
      | none,some fail => [s!"let skip = {round visit};",
          s!"if skip > {room}" ++ " { " ++ fail ++ " }",advance]
      | none,none => [s!"let last = {visit}.min(tail - {plan.extent});",s!"let skip = {round "last"};",advance]
    String.intercalate "\n" ([s!"if {pos} < {limit}" ++ " {",
      s!"let tail = (v{plan.view}.len() as u64).saturating_sub({pos});",
      s!"if tail >= {minimum}" ++ " {"] ++ skip ++
      [refuse.elim "}" (fun exit => "} else { " ++ exit ++ " }"),
       finish.elim "}" (fun exit => "} else { " ++ exit ++ " }"),""])

end Vive.Core.Rust
