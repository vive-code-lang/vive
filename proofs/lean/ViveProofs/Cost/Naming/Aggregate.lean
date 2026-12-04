-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Naming.Meter
import ViveProofs.Cost.Inlining.Source

/-! Bound all fresh-name probes in the generated frames of any successful source export. -/
namespace ViveProofs.Cost.Naming

open Vive Vive.Surface.NameSupply

open Vive.Surface.Export
open Inlining (slots physical localDecl plan retained ReadyPlan)
open Worklist (weight)

variable {parts : Retained.Frames}

def bulk (g : Graph) (n : String) := slots (localDecl g n) true + Inlining.linesAt g n

theorem input_slots (i : Input) (g : Graph) (n : String) :
    Inlining.homesAt i g n + uncharged i g n = slots (localDecl g n) true := by
  let d := localDecl g n
  let fs := d.procedure.get!.frame.formals
  have max_ : formals d (n == i.entry) ≤ fs.length := by
    unfold formals
    split <;> first | exact Nat.le_refl _ | exact List.length_filter_le ..
  change formals d (n == i.entry) + Inlining.homes d.body.toList +
    (fs.length - formals d (n == i.entry)) = fs.length + Inlining.homes d.body.toList
  omega

theorem amount (i : Input) (g : Graph) (n : String) : unit i g n + uncharged i g n = 4 + bulk g n := by
  have exact_ := input_slots i g n
  unfold unit bulk
  omega

def volume (g : Graph) := weight (bulk g) (physical g)
def aggregate (g : Graph) := 2*volume g + 4*(physical g).length

theorem base_price (i : Input) (g : Graph) :
    weight (unit i g) (physical g) ≤ volume g + 4*(physical g).length := by
  have ceiling := Inlining.smaller (xs:=physical g) (g:=fun n=>4+bulk g n) (f:=unit i g)
    (fun n _=>by change unit i g n ≤ 4+bulk g n; have e := amount i g n; omega)
  rw [Inlining.overhead] at ceiling
  unfold volume
  omega

theorem charge_all (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (leaf : Inlining.Leaves i g m) (f : String→Nat)
    (each : ∀ n ∈ retained i g parts, f n + 4 ≤ foldedPrice i g m n + uncharged i g n) :
    weight f (retained i g parts) ≤ aggregate g := by
  let d := retained i g parts
  let extra := Inlining.copies i g m (unit i g)
  have increased : weight f d ≤ weight (fun n=>bulk g n+extra n) d := by
    apply Inlining.smaller
    intro n h
    have all := each n h
    have used := amount i g n
    unfold foldedPrice at all
    dsimp only [extra]
    omega
  rw [Inlining.plus] at increased
  have one : weight (bulk g) d ≤ volume g := Inlining.retained_cost p _
  have two : weight extra d ≤ volume g + 4*(physical g).length :=
    Nat.le_trans (Nat.le_trans (Inlining.retained_cost p _) (Inlining.once_per_unit p idx leaf _)) (base_price ..)
  change weight f d ≤ _
  unfold aggregate
  omega

theorem fallback_count (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (fallback : (choose g i.entry m).selected = .shared) (ready : ReadyPlan i g m sym parts)
    (valid : Inlining.Intervals (plan i g m)) :
    ∃ table : String→Nat × Nat, (∀ n ∈ retained i g parts, Counted i g m parts n (table n)) ∧
      weight (cost table) (retained i g parts) ≤ aggregate g := by
  have leaves := Inlining.folding_leaves p fallback
  obtain ⟨table,one⟩ := measures p ready (folded_price p idx leaves) valid
  exact ⟨table,fun n h=>(one n h).1,charge_all p idx leaves _ (fun n h=>(one n h).2)⟩

def Cap (i : Input) (g : Graph) (m : Surface.CallPlan.Mode) (parts : Retained.Frames) (table : String→Nat × Nat) :=
  if (choose g i.entry m).selected == .inline then
    (∀ n ∈ retained i g parts, cost table n ≤ 8956 + uncharged i g n) ∧ cost table i.entry ≤ 8956
  else weight (cost table) (retained i g parts) ≤ aggregate g

/-- For every procedure published by the production exporter, count
    both probes and names held during the recursive expansion. -/
theorem source_probes (built : Surface.Program.exportInputs p entries path = .ok i)
    (issued : produce i m sym = .ok out) :
    ∃ g parts counts, Export.Prepared i g ∧ ReadyPlan i g m sym parts ∧
      Inlining.generated i out = Inlining.definitions i g sym parts ∧
      (∀ n ∈ retained i g parts, Counted i g m parts n (counts n)) ∧ Cap i g m parts counts := by
  obtain ⟨g,_,ready,_⟩ := (Inlining.product ..).mp issued
  obtain ⟨parts,plan_,layout⟩ := Inlining.issued ready issued
  have inp := Inlining.inputs built
  have layout_ := Inlining.generated_eq layout
  by_cases selected : (choose g i.entry m).selected = .inline
  · obtain ⟨table,paid,root⟩ := inline_count ready inp.indexed selected plan_ inp.ranges
    refine ⟨g,parts,table,ready,plan_,layout_,fun n h=>(paid n h).1,?_⟩
    unfold Cap
    rw [selected]
    exact ⟨fun n h=>(paid n h).2,root⟩
  have shared : (choose g i.entry m).selected = .shared := by
    cases e : choose g i.entry m <;> simp [e,Reason.selected] at selected ⊢
  obtain ⟨table,covers,bound⟩ := fallback_count ready inp.indexed shared plan_ inp.ranges
  refine ⟨g,parts,table,ready,plan_,layout_,covers,?_⟩
  unfold Cap; rw [shared]
  exact bound

end ViveProofs.Cost.Naming
