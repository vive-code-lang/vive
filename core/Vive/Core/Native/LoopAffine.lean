-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Instructions
import Vive.Core.Native.Debug
import Vive.Core.Optimize.Loops.Affine.Lower

namespace Vive.Core.Native
open Vive.C (Statement)
open Loops.Affine

private def affineStep (e : Emitter) (cleanups : List (List Nat)) (sites : GuardedAccess.Sites e.proc e.elisions.descriptors) (entry pc : Nat) :
    Result Statement := do
  let .step op yes no := e.proc.code[pc]! | throw "invalid affine body instruction"
  -- Neighbor fusion in the scalar emitter may jump to a subsequent PC.
  -- Each projected point already records its complete operation sequence.
  if let .bin fn dst x y := op then
    return e.atPC pc (.text (e.place dst ++ " = " ++ Instructions.binExpr e.layout.namePrefix fn (e.arg x) (e.arg y) ++ ";"))
  let next := s!"aff_next_{entry}_{pc}"
  let text ← Instructions.emitOp e cleanups pc op yes no .ordinary sites[pc]?
  return e.atPC pc (text.retarget (C.label yes) next ++ "\n" ++ Statement.mark next ++ " ;")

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

private def affineActions (e : Emitter) (plan : Loops.Affine.Plan e.proc)
    (stage : Stage) (cleanups : List (List Nat)) (sites : GuardedAccess.Sites e.proc e.elisions.descriptors)
    (code : Point.Code) : Result (List Statement) := do
  match code with
  | .done => return []
  | .bind axis home tail =>
    let name := if axis == Point.columnAxis stage then "aff_column" else "aff_row"
    return .text s!"{e.place home} = {name};" :: (← affineActions e plan stage cleanups sites tail)
  | .site pc tail =>
    return (← affineStep e cleanups sites plan.entry pc) :: (← affineActions e plan stage cleanups sites tail)
  | .axis axis children tail =>
    let dim := stage.dimensions[axis]!
    let count := s!"aff_count_{axis}"; let atPoint := s!"aff_axis_{axis}"
    let body := Statement.join "\n" (← affineActions e plan stage cleanups sites children)
    let loop : Statement := "{\n" ++ s!"const uint64_t {count} = {e.arg dim.limit};\n" ++
      s!"for (uint64_t {atPoint} = 0; {atPoint} < {count}; ++{atPoint}) " ++ "{\n" ++
      s!"{e.place dim.home} = {atPoint};\n" ++ body ++ "\n}\n" ++ s!"{e.place dim.home} = {count};\n" ++ "}"
    return loop :: (← affineActions e plan stage cleanups sites tail)

private def arrayBase (e : Emitter) (a : Access) : String :=
  e.storagePlace a.view ++ ".data" ++ (a.address.base.map (fun i => " + " ++ e.place i)).getD "" ++
    (if a.address.offset == 0 then "" else s!" + UINT64_C({a.address.offset})")

private def pointAddress (base : String) (a : Access) (row column : String) : String :=
  s!"{base} + {row} * UINT64_C({a.address.row}) + {column} * UINT64_C({a.address.column})"

private def packedSymbol (e : Emitter) (entry : Nat) : String :=
  e.helperSymbols (s!"transpose_{e.procedureId e.proc.decl.name}_{entry}")

/-- Zip groups of 1, 2, 4, … lanes across pairs of rows. Each stage moves one
    axis bit into the lane index. The final registers are in bit-reversed column order. -/
private def packedTile (copy : Transpose) (lanes : Nat) : String := Id.run do
  let width := copy.input.width
  let input := pointAddress "src" copy.input "aff_row_start" "aff_column_start"
  let output := pointAddress "dst" copy.output "aff_row_start" "aff_column_start"
  let reg := fun (stage row : Nat) => s!"pack_{stage}_{row}"
  let mut lines := #[s!"typedef uint{8*width}_t pack __attribute__((vector_size({width*lanes})));"]
  for row in [:lanes] do
    let dest := reg 0 row
    lines := lines.push s!"pack {dest}; (memcpy)(&{dest}, {input} + UINT64_C({row * copy.input.address.column}), sizeof(pack));"
  let levels := Nat.log2 lanes
  for stage in [:levels] do
    let bit := 2^stage
    for row in [:lanes] do
      let side := row &&& bit
      let low := row - side
      let mask := (List.range lanes).map fun lane =>
        let group := lane / (2*bit) * bit + lane % bit
        let half := if side == 0 then 0 else lanes / 2
        toString (group + half + (if lane &&& bit == 0 then 0 else lanes))
      lines := lines.push s!"pack {reg (stage+1) row} = __builtin_shufflevector({reg stage low}, {reg stage (low+bit)}, {String.intercalate ", " mask});"
  for row in [:lanes] do
    let column := (List.range levels).foldl (fun index b => 2*index + ((row >>> b) &&& 1)) 0
    lines := lines.push s!"(memcpy)({output} + UINT64_C({row * copy.output.address.row}), &{reg levels column}, sizeof(pack));"
  return String.intercalate "\n" lines.toList

/-- The plan's disjointness guard grants independent source and destination
    loans for the entire rectangle, including each scalar fringe. -/
def Emitter.packedTranspose (e : Emitter) (entry : Nat) (copy : Transpose) : String := Id.run do
  let lanes := 8
  let packed := packedTile copy lanes
  -- Full-tile induction advances by a constant. Each remaining point belongs
  -- either to the last column strip or to a row below the full rectangle.
  let edge := "(memcpy)(" ++ pointAddress "dst" copy.output "aff_row" "aff_column" ++ ", " ++
    pointAddress "src" copy.input "aff_row" "aff_column" ++ s!", {copy.input.width});"
  let fringe := fun (r0 r1 c0 c1 : String) =>
    (s!"for (uint64_t aff_row = {r0}; aff_row < {r1}; ++aff_row) " ++ "{\n" ++
      s!"for (uint64_t aff_column = {c0}; aff_column < {c1}; ++aff_column) " ++ "{\n") ++ edge ++ "\n}\n}\n"
  return s!"static inline void {packedSymbol e entry}(const uint8_t *VV_RESTRICT src, uint8_t *VV_RESTRICT dst, uint64_t aff_rows, uint64_t aff_columns) " ++ "{\n" ++
    s!"const uint64_t full_rows = aff_rows - aff_rows % {lanes}, full_columns = aff_columns - aff_columns % {lanes};\n" ++
    s!"for (uint64_t aff_row_start = 0; aff_row_start < full_rows; aff_row_start += {lanes}) " ++ "{\n" ++
    s!"for (uint64_t aff_column_start = 0; aff_column_start < full_columns; aff_column_start += {lanes}) " ++ "{\n" ++
    packed ++ "\n}\n}\n" ++
    fringe "0" "full_rows" "full_columns" "aff_columns" ++
    fringe "full_rows" "aff_rows" "0" "aff_columns" ++ "}"

private def affineBody (e : Emitter) (plan : Loops.Affine.Plan e.proc) (point : Statement) : Statement := Id.run do
  let scalar := plan.iterators.foldr (affineFor (toString plan.blockSize)) point
  let some copy := plan.transposeCopy? | return scalar
  let call := Statement.text <| s!"{packedSymbol e plan.entry}({arrayBase e copy.input}, {arrayBase e copy.output}, aff_rows, aff_columns);"
  return Statement.target "VV_HAS_BUILTIN(__builtin_shufflevector)" call scalar

def affineLoop (e : Emitter) (plan : Loops.Affine.Approved e.proc) (original : Statement)
    (cleanups : List (List Nat) := []) : Result Statement := do
  let spelling : Spelling := ⟨e.place,(fun n => s!"UINT64_C({n})"),(fun v => s!"{e.storagePlace v}.len"),
    fun x y => s!"!vv_byte_ranges_overlap({e.storagePlace x}.data, {e.storagePlace x}.len, {e.storagePlace y}.data, {e.storagePlace y}.len)"⟩
  let mut pieces := []
  let mut finish := []
  let sites := GuardedAccess.point plan
  for stage in plan.stages do
    if let some row := stage.row then
      finish := finish ++ [Statement.text s!"{e.place row} = aff_rows;"]
    pieces := pieces ++ (← affineActions e plan stage cleanups sites (Point.program stage))
    finish := finish ++ [Statement.text s!"{e.place stage.column} = {plan.columnLimit spelling "(aff_rows - 1)"};"]
  let point := Statement.join "\n" pieces
  let point := if (plan.dimensions[1]?).any (·.dependent.isSome) then
    Statement.text s!"if (aff_column < {plan.columnLimit spelling "aff_row"}) " ++ "{\n" ++ point ++ "\n}" else point
  let body := affineBody e plan point
  let guards := plan.guards spelling
  let fast : Statement := "{\n" ++ s!"const uint64_t aff_rows = {e.arg plan.rows}, aff_columns = {e.arg plan.columns};\n" ++
    "if (" ++ String.intercalate " && " guards ++ ") {\n" ++ body ++ "\n" ++
    Statement.join "\n" finish ++ "\n" ++ C.go plan.exit ++ "\n}\n}"
  return Statement.whenTarget Target.speed fast ++ "\n" ++ original

end Vive.Core.Native
