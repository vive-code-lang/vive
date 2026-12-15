-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Affine.Schedule
import Vive.Core.Optimize.LiveOut

namespace Vive.Core.Loops.Affine

structure Transpose where
  input : Access
  output : Access
  deriving Inhabited

abbrev Transpose.contiguous (copy : Transpose) :=
  copy.input.width = copy.output.width ∧
  copy.input.address.row = copy.input.width ∧ copy.output.address.column = copy.input.width ∧
  copy.input.address.rowDivisor = 1 ∧ copy.input.address.columnDivisor = 1 ∧
  copy.output.address.rowDivisor = 1 ∧ copy.output.address.columnDivisor = 1

abbrev Transpose.Covered (copy : Transpose) (r : Region) :=
  copy.contiguous ∧ ∃ s ∈ r.stages.toList, copy.input ∈ s.accesses.toList ∧ copy.output ∈ s.accesses.toList

/-- A direct copy-like permutation streams one axis on input and the other
    on output. Arithmetic pipelines and broadcast/quotient accesses keep the
    general footprint model. -/
private def Region.transpose? (r : Region) : Option {c : Transpose // c.Covered r} :=
  match stages : r.stages with
  | #[s] =>
    match pair : s.accesses with
    | #[a,b] => do
      guard (s.copiesElement && s.dimensions.all (·.dependent.isNone))
      let copy : Transpose := if a.write then ⟨b,a⟩ else ⟨a,b⟩
      let unit := copy.input.width
      guard (!copy.input.write && copy.output.write && unit > 0 &&
        copy.input.address.column > unit && copy.output.address.row > unit)
      if h : copy.contiguous then
        return ⟨copy,h,s,by simp [stages],by cases e : a.write <;> simp [copy,e,pair]⟩
      none
    | _ => none
  | _ => none

/-- A packed memory copy may omit scalar point operations only when all
    their results die at the continuation. Writing a place or executing a
    call still requires ordinary point lowering. -/
private def Plan.packable (p : Plan proc) (copy : Transpose) : Option Unit := do
  guard ([1,2,4,8].contains copy.input.width && copy.input.view != copy.output.view)
  let cols ← p.caps.columns
  guard (copy.output.address.row ≥ cols * copy.input.width)
  let stage := p.stages[0]!
  let mut scratch := []
  for pc in stage.beforeColumn ++ stage.body do
    match proc.graph.sites[pc]!.instruction with
    | .step (.bin _ (.value h ..) ..) .. | .step (.set (.value h ..) _) ..
    | .step (.select _ (.value h ..) ..) .. | .step (.byteLoad (.value h ..) ..) .. =>
      if some h != stage.row && h != stage.column then scratch := h :: scratch
    | .step (.byteStore ..) .. | .step (.cmp ..) .. => pure ()
    | _ => return ← none
  guard (Optimizer.hiddenAt proc p.exit scratch)

def Plan.transposeCopy? (p : Plan proc) : Option Transpose := do
  guard (p.kind == .tile)
  let copy ← p.toRegion.transpose?
  p.packable copy.val
  return copy.val

theorem Plan.copy_covered (p : Plan proc) (chosen : p.transposeCopy? = some copy) : copy.Covered p.toRegion := by
  simp only [transposeCopy?, Option.bind_eq_bind, Option.bind_eq_some, Option.pure_def, Option.some.injEq] at chosen
  obtain ⟨_,_,hit,_,_,_,rfl⟩ := chosen
  exact hit.property

end Vive.Core.Loops.Affine
