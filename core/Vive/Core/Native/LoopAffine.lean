-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Instructions
import Vive.Core.Optimize.Loops.Affine.Lower

namespace Vive.Core.Native
open Vive.C (Statement)
open Loops.Affine

private def affineStep (e : Emitter) (cleanups : List (List Nat)) (entry pc : Nat) :
    Result Statement := do
  let .step op yes no := e.proc.code[pc]! | throw "invalid affine body instruction"
  -- Neighbor fusion in the scalar emitter may jump to a subsequent PC.
  -- Each projected point already records its complete operation sequence.
  if let .bin fn dst x y := op then
    return Statement.text (e.place dst ++ " = " ++ Instructions.binExpr e.layout.namePrefix fn (e.arg x) (e.arg y) ++ ";")
  let next := s!"aff_next_{entry}_{pc}"
  let text ← Instructions.emitOp e cleanups pc op yes no .ordinary true
  return text.retarget (C.label yes) next ++ "\n" ++ Statement.mark next ++ " ;"

private def affineFor (size : String) (it : Iterator) (body : Statement) : Statement := Id.run do
  match it with
  | .full a | .withinTile a =>
    let (first,limit) := match it with
      | .withinTile _ => (a.start,a.stop)
      | _ => ("0",a.count)
    return s!"for (uint64_t {a.point} = {first}; {a.point} < {limit}; ++{a.point}) " ++
      "{\n" ++ body ++ "\n}"
  | .tiles a =>
    return s!"for (uint64_t {a.start} = 0, {a.stop}; {a.start} < {a.count}; {a.start} = {a.stop}) " ++
      "{\n" ++ s!"{a.stop} = {a.count} - {a.start} < {size} ? {a.count} : {a.start} + {size};\n" ++ body ++ "\n}"

private partial def affineActions (e : Emitter) (plan : Loops.Affine.Plan e.proc)
    (stage : Stage) (cleanups : List (List Nat)) (actions : List Action) : Result Statement := do
  let mut pieces := []
  for action in actions do
    match action with
    | .site pc => pieces := (← affineStep e cleanups plan.entry pc) :: pieces
    | .repeatAxis axis children =>
      let dim := stage.dimensions[axis]!
      let count := s!"aff_count_{axis}"; let atPoint := s!"aff_axis_{axis}"
      let body ← affineActions e plan stage cleanups children
      let loop : Statement := "{\n" ++ s!"const uint64_t {count} = {e.arg dim.limit};\n" ++
        s!"for (uint64_t {atPoint} = 0; {atPoint} < {count}; ++{atPoint}) " ++ "{\n" ++
        s!"{e.place dim.home} = {atPoint};\n" ++ body ++ "\n}\n" ++ s!"{e.place dim.home} = {count};\n" ++ "}"
      pieces := loop :: pieces
  return Statement.join "\n" pieces.reverse

private def wordPairs (e : Emitter) (copy : WordPairs) : Statement := Id.run do
  let pointer := fun (a : Access) => e.place a.view ++ ".data" ++
    (a.address.base.map (fun i => " + " ++ e.place i)).getD "" ++
    (if a.address.offset == 0 then "" else s!" + UINT64_C({a.address.offset})")
  return Statement.text <| "vv_transpose_word_pairs(" ++ pointer copy.input ++
    s!", UINT64_C({copy.input.address.column}), " ++ pointer copy.output ++
    s!", UINT64_C({copy.output.address.row}), aff_rows, aff_columns, {copy.panelColumns});"

def affineLoop (e : Emitter) (plan : Loops.Affine.Plan e.proc) (original : Statement)
    (cleanups : List (List Nat) := []) : Result Statement := do
  let spelling : Spelling := ⟨e.place,(fun n => s!"UINT64_C({n})"),(fun v => s!"{e.place v}.len"),
    fun x y => s!"!vv_byte_ranges_overlap({e.place x}.data, {e.place x}.len, {e.place y}.data, {e.place y}.len)"⟩
  let mut pieces := []
  let mut finish := []
  for stage in plan.stages do
    if let some row := stage.row then
      pieces := pieces ++ [Statement.text s!"{e.place row} = aff_row;"]
      finish := finish ++ [Statement.text s!"{e.place row} = aff_rows;"]
    pieces := pieces ++ (← stage.beforeColumn.toList.mapM (affineStep e cleanups plan.entry))
    pieces := pieces ++ [Statement.text s!"{e.place stage.column} = aff_column;"]
    pieces := pieces ++ [← affineActions e plan stage cleanups (if stage.actions.isEmpty then stage.body.toList.map Action.site else stage.actions)]
    finish := finish ++ [Statement.text s!"{e.place stage.column} = {plan.columnLimit spelling "(aff_rows - 1)"};"]
  let point := Statement.join "\n" pieces
  let point := if (plan.dimensions[1]?).any (·.dependent.isSome) then
    Statement.text s!"if (aff_column < {plan.columnLimit spelling "aff_row"}) " ++ "{\n" ++ point ++ "\n}" else point
  let native := if e.loops.policies.c.tileTarget.isNone then plan.nativeTiles else none
  let (size, declaration) := match native with
    | some tiles =>
      ("aff_tile", "enum { aff_tile = " ++ s!"VV_TRANSPOSE_TILE({tiles.arm}, {tiles.x86}, {plan.blockSize})" ++ " };\n")
    | none => (toString plan.blockSize, "")
  let body := Statement.text declaration ++ plan.iterators.foldr (affineFor size) point
  let body := match native.bind (·.wordPairs) with
    | some copy => Statement.target "defined(VV_X86_TRANSPOSE_PAIRS)" (wordPairs e copy) body
    | none => body
  let guards := plan.guards spelling
  let fast : Statement := "{\n" ++ s!"const uint64_t aff_rows = {e.arg plan.rows}, aff_columns = {e.arg plan.columns};\n" ++
    "if (" ++ String.intercalate " && " guards ++ ") {\n" ++ body ++ "\n" ++
    Statement.join "\n" finish ++ "\n" ++ C.go plan.exit ++ "\n}\n}"
  return Statement.whenTarget Target.boundedCopySpeed fast ++ "\n" ++ original

end Vive.Core.Native
