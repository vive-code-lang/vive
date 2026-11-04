-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Schedule
import Vive.Core.Optimize.LiveOut

namespace Vive.Core.Loops.Affine

structure Transpose where
  input : Access
  output : Access
  deriving Inhabited

/-- A direct copy-like permutation streams one axis on input and the other
    on output. Arithmetic pipelines and broadcast/quotient accesses keep the
    general footprint model. -/
def Region.transpose? (r : Region) : Option Transpose := do
  let #[stage] := r.stages | none
  guard (stage.copiesElement && stage.dimensions.all (·.dependent.isNone))
  let [a,b] := stage.accesses.toList | none
  let (src,dst) := if a.write then (b,a) else (a,b)
  guard (!src.write && dst.write && src.width == dst.width && src.width > 0)
  let simple := fun (a : Access) => a.address.rowDivisor == 1 && a.address.columnDivisor == 1
  guard (simple src && simple dst)
  let unit := src.width
  guard (src.address.row == unit && dst.address.column == unit &&
    src.address.column > unit && dst.address.row > unit)
  return ⟨src,dst⟩

def Region.transposeElement? (r : Region) : Option Nat :=
  r.transpose?.map (·.input.width)

structure WordPairs extends Transpose where
  panelColumns : Nat
  deriving Inhabited

/-- The calibrated Xeon lowering pays for its loop over complete 2×2 groups.
    Successive row pairs reuse input lines across a panel. The byte pitch
    determines how many of the 64 L1 sets a column stream can visit. Reserve
    half of each 12-way set for the input. -/
private def wordPairPanel? (rows cols pitch : Nat) : Option Nat := do
  guard ((rows / 2) * (cols / 2) ≥ 32)
  let indexSpan := 64 * 64
  let sets := min 64 (indexSpan / Nat.gcd indexSpan pitch)
  return min (cols - cols % 2) (6 * sets)

/-- A packed memory copy may omit scalar point operations only when all
    their results die at the continuation. Writing a place or executing a
    call still requires ordinary point lowering. -/
def Plan.wordPairs? (p : Plan proc) (copy : Transpose) (rows cols : Nat) : Option WordPairs := do
  guard (copy.input.width == 8 && copy.input.view != copy.output.view &&
    copy.output.address.row ≥ cols * 8)
  let panel ← wordPairPanel? rows cols copy.input.address.column
  let stage := p.stages[0]!
  let mut scratch := []
  for pc in stage.beforeColumn ++ stage.body do
    match proc.graph.sites[pc]!.instruction with
    | .step (.bin _ (.value h ..) ..) .. | .step (.set (.value h ..) _) ..
    | .step (.select _ (.value h ..) ..) .. | .step (.byteLoad (.value h ..) ..) .. =>
      if some h != stage.row && h != stage.column then scratch := h :: scratch
    | .step (.byteStore ..) .. => pure ()
    | _ => return ← none
  guard (Optimizer.hiddenAt proc p.exit scratch)
  return ⟨copy,panel⟩

end Vive.Core.Loops.Affine
