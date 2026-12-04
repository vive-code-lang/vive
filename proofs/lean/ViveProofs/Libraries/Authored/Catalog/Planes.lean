-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.Rule
import Vive.Core.Reference.Library.BytePlane.Projection

/-! Read-only and mutable planes validate the same signed-pitch
    grid. Logical rows omit the caller’s readable padding. -/
namespace ViveProofs.Libraries.Authored
open Vive.Core

namespace Catalog.Planes
open Reference.Library.BytePlane
private def frame := "retains the original descriptor, arguments and all memory"
def plane (padded : Bool) := rule "BytePlane.create" "a byte view of representable length and word grid parameters"
  (if padded then "packs origin, pitch, logical and readable widths and row count" else "the readable width equals the logical width")
  "refuses when the logical width exceeds the readable width or a nonempty row would lie outside the source"
  frame "constant" (create padded) (Reader.open? padded)
def row (full : Bool) := rule "BytePlane.fetch" "a plane, its byte view and a row index"
  (if full then "returns the complete readable row including padding" else "returns the logical prefix of the selected row")
  "refuses an out-of-range index or an invalid row" frame "constant" (fetch full) (Reader.read? full)
def registry : Registry
  | "byte_plane",[] | "byte_plane_mut",[] => some (plane false)
  | "byte_plane_padded",[] | "byte_plane_mut_padded",[] => some (plane true)
  | "byte_plane_row",[] | "byte_plane_row_mut",[] => some (row false)
  | "byte_plane_readable",[] | "byte_plane_mut_readable",[] => some (row true)
  | _,_ => none
end Catalog.Planes

end ViveProofs.Libraries.Authored
