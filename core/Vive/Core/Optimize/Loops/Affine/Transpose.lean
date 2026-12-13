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
  let [stage] := r.stages.toList | none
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

def Plan.transposeCopy? (p : Plan proc) : Option Transpose :=
  if p.kind == .tile then p.toRegion.transpose?.filter (fun copy => (p.packable copy).isSome) else none


def Transpose.contiguous (copy : Transpose) :=
  copy.input.width = copy.output.width ∧
  copy.input.address.row = copy.input.width ∧ copy.output.address.column = copy.input.width ∧
  copy.input.address.rowDivisor = 1 ∧ copy.input.address.columnDivisor = 1 ∧
  copy.output.address.rowDivisor = 1 ∧ copy.output.address.columnDivisor = 1

theorem Plan.copy_covered (p : Plan proc) (chosen : p.transposeCopy? = some copy) :
    copy.contiguous ∧ ∃ s ∈ p.stages.toList, copy.input ∈ s.accesses.toList ∧ copy.output ∈ s.accesses.toList := by
  unfold transposeCopy? at chosen
  split at chosen <;> try contradiction
  have picked : p.toRegion.transpose? = some copy := by
    cases h : p.toRegion.transpose? <;> simp [h,Option.filter] at chosen
    exact congrArg some chosen.2
  unfold Region.transpose? at picked
  split at picked <;> try contradiction
  rename_i stage stages
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some.mp picked
  split at rest <;> try contradiction
  rename_i a b pair
  cases h : a.write <;> simp [h,Option.bind_eq_some,guard] at rest
  all_goals
    obtain ⟨_,_,_,got⟩ := rest
    cases got
    simp only [stages,List.mem_singleton,exists_eq_left,pair,List.mem_cons,List.not_mem_nil,or_false]
    simp_all [Transpose.contiguous]

end Vive.Core.Loops.Affine
