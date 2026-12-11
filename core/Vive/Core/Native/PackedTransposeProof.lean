-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.PackedTranspose

namespace Vive.Core.Native.PackedTranspose

private def origin (lanes : Nat) (pick : Selection) : Nat → Nat → Nat → Nat × Nat
  | 0, row, lane => (row,lane)
  | stage+1, row, lane =>
    let bit := 2^stage
    let pos := pick bit row lane
    let (x,y) := pair bit row
    origin lanes pick stage (if pos < lanes then x else y) (pos % lanes)

/-- The source position in each emitted pack, for all used square tiles. -/
theorem ordered_columns : [1,2,3].all (fun depth =>
    let n := 2^depth
    (List.range n).all (fun j => (List.range n).all
      (fun i => origin n (select n) depth (column depth j) i == (i,j)))) = true := by
  decide

/-- A deinterleaved vector contains one column of the source records in order. -/
theorem ordered_fields : [recordLanes,tileLanes].all (fun lanes => [1,2,3].all (fun depth =>
    let cols := 2^depth
    (defaultBlock cols :: smallerBlocks cols lanes).all fun block =>
      (List.range cols).all (fun f => (List.range lanes).all fun i =>
        let (r,j) := origin lanes (splitBlock cols lanes block) depth (fieldRegister block f) i
        r*lanes+j == i*cols+f))) = true := by
  decide

end Vive.Core.Native.PackedTranspose
