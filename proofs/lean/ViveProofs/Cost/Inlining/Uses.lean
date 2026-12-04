-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Leaves

/-! Weighted aggregate charges for automatic folding count each selected leaf at most once. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

variable {parts : Retained.Frames}

theorem physical_refs (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (mem : x ∈ physical g) :
    (Export.physicalCalls i).getD x #[] = callsOf (localDecl g x) := by
  have key := p.reached idx mem
  have ok : i.frameIndex.declarations[x]? = some i.frameIndex.declarations[x] := Std.HashMap.getElem?_eq_some_getElem
  unfold localDecl
  rw [p.decls,read_decl ok]
  change i.frameIndex.physical.getD x #[] = _
  rw [Std.HashMap.getD_eq_getD_getElem?,idx.edges,ok]; rfl

theorem leaf_occurrences (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (mem : x ∈ physical g) (f : String→Nat) :
    copies i g m f x ≤ weight (active i g m f) (CallPlan.children (Export.physicalCalls i) x) := by
  have good (y) (nz : active i g m f y ≠ 0) : y ∈ Export.physicalCalls i ∧ Source.Targets.name y = y := by
    have selected : y ∈ (plan i g m).selected := by
      by_cases h : (plan i g m).selected.contains y
      · exact Std.HashSet.mem_iff_contains.mpr h
      simp [active,h] at nz
    exact ⟨(idx.keys y).mpr (p.reached idx (candidate p selected)),normal_candidate p idx selected⟩
  have raw := local_refs (Export.physicalCalls i) (active i g m f) (localDecl g x).body.toList good
  rw [←Export.calls_of,←physical_refs p idx mem] at raw
  exact raw

theorem flatten {g : α→List β} (f : β→Nat) (xs : List α) :
    weight (fun x => weight f (g x)) xs = weight f (xs.flatMap g) := by
  induction xs <;> simp_all [Worklist.weight_append]

theorem visits (graph : Surface.CallPlan.Calls) (target : String) (xs : List String) :
    (xs.flatMap (CallPlan.children graph)).count target = weight (CallPlan.multiplicity graph target) xs := by
  induction xs <;> simp_all [CallPlan.multiplicity]

theorem single_use (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (leaves : Leaves i g m) (f : String→Nat) :
    weight (copies i g m f) (physical g) ≤ weight (active i g m f) (physical g) := by
  let pool := physical g
  let rate := active i g m f
  let graph := Export.physicalCalls i
  let targets := pool.flatMap (CallPlan.children graph)
  have billed : weight (copies i g m f) pool ≤ weight (fun n=>weight rate (CallPlan.children graph n)) pool :=
    smaller (fun _ h=>leaf_occurrences p idx h f)
  rw [flatten] at billed
  have bound : ∀ y ∈ targets, rate y ≠ 0 → y ∈ pool ∧ targets.count y ≤ 1 := by
    intro y _ nz
    have take_ : y ∈ (plan i g m).selected := by
      by_cases h : (plan i g m).selected.contains y
      · exact Std.HashSet.mem_iff_contains.mpr h
      simp [rate,active,h] at nz
    refine ⟨candidate p take_,?_⟩
    have count := (leaves y take_).2.2
    rw [←p.physical] at count
    unfold targets
    rw [visits]
    change weight (CallPlan.multiplicity (Export.physicalCalls i) y) g.physical.order.toList ≤ 1
    omega
  have le_ := Worklist.copies 1 bound
  rw [Nat.one_mul] at le_
  exact Nat.le_trans billed le_

theorem once_per_unit (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (leaves : Leaves i g m) (f : String→Nat) :
    weight (copies i g m f) (physical g) ≤ weight f (physical g) := by
  refine Nat.le_trans (single_use p idx leaves f) (smaller (fun x _ => ?_))
  unfold active; split <;> omega

theorem retained_cost (p : Export.Prepared i g) (f : String→Nat) :
    weight f (retained i g parts) ≤ weight f (physical g) := by
  apply Worklist.within ((ordered p).sublist List.filter_sublist)
  intro x used _
  have path := (Export.order p x).mp (List.mem_filter.mp used).1
  rw [physical,p.physical,CallPlan.reachable]
  exact path

theorem frames_le (p : Export.Prepared i g) : (retained i g parts).length ≤ (physical g).length := by
  simpa using retained_cost (parts:=parts) p (fun _=>1)

theorem times (f : α→Nat) (k : Nat) (xs : List α) : weight (fun x=>k*f x) xs = k*weight f xs := by
  induction xs <;> simp_all [Nat.mul_add]

theorem plus (f h : α→Nat) (xs : List α) : weight (fun x=>f x+h x) xs = weight f xs+weight h xs := by
  induction xs <;> simp_all <;> omega

def originals (g : Graph) := weight (linesAt g) (physical g)
def chargedSlots (i : Input) (g : Graph) := weight (homesAt i g) (physical g)
def helperCharge (i : Input) (g : Graph) (m : Surface.CallPlan.Mode) :=
  weight (active i g m (fun n=>(base i g n).lines)) (physical g)

theorem helper_charge : helperCharge i g m ≤ 6*(physical g).length + 3*chargedSlots i g + 2*originals g := by
  let f := fun n => (base i g n).lines
  have upper : helperCharge i g m ≤ weight f (physical g) :=
    smaller (fun x _ => by unfold active; split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _)
  dsimp only [f,base] at upper
  simp only [plus,times] at upper
  have fixed : weight (fun _ : String=>6) (physical g) = 6*(physical g).length := by
    simpa [tick_zero] using overhead (fun _ : String=>0) 6 (physical g)
  rw [fixed] at upper
  exact upper

end ViveProofs.Cost.Inlining
