-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Rust.Blocks
import Vive.Core.Optimize.Loops.Affine.Lower

namespace Vive.Core.Rust
open Loops.Affine

private def affineStep (emitter : Emitter) (edge : Edge) (pc : Nat) : Result String := do
  let .step op _ no := emitter.plan.proc.code[pc]! | throw "invalid affine body instruction"
  if let .call name _ args ranges := op then
    return (← call emitter.workers name args ranges (edge pc no)) ++ " if !ok { " ++ edge pc no ++ " }"
  let next := s!"'aff_step_{pc}"
  let statement ← primitive emitter.schema emitter.plan.proc.decl emitter.values op
  return next ++ ": { " ++ statement ⟨s!"break {next};",edge pc no,emitter.fn.table,true,emitter.plan.bitDemand.read pc,emitter.plan.bitDemand.branches[pc]?⟩ ++ " }"

private def affineFor (size : Nat) (it : Iterator) (body : String) := Id.run do
  match it with
  | .full a | .withinTile a =>
    let (first,limit) := match it with
      | .withinTile _ => (a.start,a.stop)
      | _ => ("0",a.count)
    return s!"for {a.point} in {first}..{limit} " ++ "{\n" ++ body ++ "\n}"
  | .tiles a =>
    return s!"for {a.start} in (0..{a.count}).step_by({size}) " ++ "{\n" ++
      s!"let {a.stop} = {a.start}.saturating_add({size}).min({a.count});\n" ++ body ++ "\n}"

private partial def affineActions (e : Emitter) (stage : Stage) (edge : Edge)
    (actions : List Action) : Result String := do
  let mut pieces := []
  for action in actions do
    match action with
    | .site pc => pieces := (← affineStep e edge pc) :: pieces
    | .repeatAxis axis children =>
      let dim := stage.dimensions[axis]!
      let count := s!"aff_count_{axis}"; let atPoint := s!"aff_axis_{axis}"
      let body ← affineActions e stage edge children
      let loop := "{\n" ++ s!"let {count} = {arg dim.limit};\nfor {atPoint} in 0..{count} " ++ "{\n" ++
        s!"v{dim.home} = {atPoint};\n" ++ body ++ "\n}\n" ++ s!"v{dim.home} = {count};\n" ++ "}"
      pieces := loop :: pieces
  return String.intercalate "\n" pieces.reverse

def affineLoop (emitter : Emitter) (plan : Loops.Affine.Plan emitter.plan.proc) (edge : Edge)
    (original : Block) : Result Block := do
  let spelling : Spelling := ⟨(fun i => s!"v{i}"),(fun n => s!"{n}u64"),(fun v => s!"(v{v}.len() as u64)"),
    fun _ _ => "false"⟩
  let mut pieces := []
  let mut finish := []
  let mut targets := original.targets
  let mut uses := original.uses
  for stage in plan.stages do
    if let some row := stage.row then
      pieces := pieces ++ [s!"v{row} = aff_row;"]
      finish := finish ++ [s!"v{row} = aff_rows;"]
    pieces := pieces ++ (← stage.beforeColumn.toList.mapM (affineStep emitter edge))
    pieces := pieces ++ [s!"v{stage.column} = aff_column;"]
    pieces := pieces ++ [← affineActions emitter stage edge (if stage.actions.isEmpty then stage.body.toList.map Action.site else stage.actions)]
    finish := finish ++ [s!"v{stage.column} = {plan.columnLimit spelling "(aff_rows - 1u64)"};"]
    for pc in stage.body do
      if let .step op _ no := emitter.plan.proc.code[pc]! then
        if op.canTakeFailure then targets := no :: targets
        if let .call name .. := op then uses := .worker name :: uses
  let point := String.intercalate "\n" pieces
  let point := if (plan.dimensions[1]?).any (·.dependent.isSome) then
    s!"if aff_column < {plan.columnLimit spelling "aff_row"} " ++ "{\n" ++ point ++ "\n}" else point
  let body := plan.iterators.foldr (affineFor plan.blockSize) point
  let guards := plan.guards spelling
  let fast := s!"let aff_rows = {arg plan.rows}; let aff_columns = {arg plan.columns};\n" ++
    "if " ++ String.intercalate " && " guards ++ " {\n" ++ body ++ "\n" ++
    String.intercalate "\n" finish ++ "\n" ++ edge plan.entry plan.exit ++ "\n}\n"
  return ⟨fast ++ original.code,(plan.exit :: targets).eraseDups,uses⟩

end Vive.Core.Rust
