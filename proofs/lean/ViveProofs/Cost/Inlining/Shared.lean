-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Uses

/-! A shared product, including automatic single-use folding, has size linear in its physical input. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

open Surface.CallPlan (Mode)

variable {parts : Retained.Frames}

/-- The width at a retained name counts actually materialized locals
    plus the formals charged by the planner. -/
def Width (i : Input) (g : Graph) (m : Mode) (parts : Retained.Frames) (name : String) (n : Nat) :=
  let d := localDecl g name
  ∃ raw k, parts.bodies[name]? = some raw ∧ Materialized (plan i g m) d raw.body k ∧ n = formals d (name == i.entry) + k

theorem width_budget (p : Export.Prepared i g) (ready : ReadyPlan i g m sym parts)
    (allowance : Allowance (plan i g m) i.entry (physical g) rate) (intervals : Intervals (plan i g m))
    (member : name ∈ retained i g parts) :
    (∃ k, Width i g m parts name k ∧ k ≤ (rate name).slots) ∧
      (publicBody i g sym parts name).body.size + 5 + 3*homesAt i g name ≤ (rate name).lines := by
  obtain ⟨path,d,raw,k,hit,find_,made⟩ := placement p ready member
  obtain ⟨w,l⟩ := allocated allowance intervals path hit made
  rw [←read_decl hit] at w l made
  exact ⟨⟨_,⟨raw,k,find_,made,rfl⟩,w⟩,by rw [public_size find_]; exact l⟩

theorem widths (p : Export.Prepared i g) (ready : ReadyPlan i g m sym parts)
    (allowance : Allowance (plan i g m) i.entry (physical g) rate) (intervals : Intervals (plan i g m)) :
    ∃ width : String→Nat, ∀ n ∈ retained i g parts, Width i g m parts n (width n) ∧ width n ≤ (rate n).slots := by
  have table (n : String) : ∃ k, n ∈ retained i g parts → Width i g m parts n k ∧ k ≤ (rate n).slots := by
    by_cases h : n ∈ retained i g parts
    · obtain ⟨k,cap⟩ := (width_budget p ready allowance intervals h).1
      exact ⟨k,fun _=>cap⟩
    exact ⟨0,fun here=>(h here).elim⟩
  exact ⟨fun n=>Classical.choose (table n),fun n=>Classical.choose_spec (table n)⟩

theorem layer_slots (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (leaves : Leaves i g m) :
    weight (fun n=>(layer i g m n).slots) (retained i g parts) ≤ 2*chargedSlots i g := by
  have used := retained_cost (parts:=parts) p (fun n=>(layer i g m n).slots)
  have more := once_per_unit p idx leaves (homesAt i g)
  change _ ≤ weight (fun n=>homesAt i g n + copies i g m (homesAt i g) n) (physical g) at used
  rw [plus] at used
  unfold chargedSlots
  omega

theorem counted (f : α→Declaration) (xs : List α) : rowCount (xs.map f) = weight (fun x=>(f x).body.size) xs := by
  induction xs <;> simp_all [rowCount]

def retainedRows (i : Input) (g : Graph) (parts : Retained.Frames) := weight (linesAt g) (retained i g parts)

theorem layer_rows (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (leaves : Leaves i g m) (ready : ReadyPlan i g m sym parts) (bounds : Intervals (plan i g m)) :
    rowCount (definitions i g sym parts) ≤ (retained i g parts).length + 2*retainedRows i g parts + helperCharge i g m := by
  let target := publicBody i g sym parts
  let extra := copies i g m (fun y => (base i g y).lines)
  let names := retained i g parts
  have cap := shared_plan p idx leaves
  have price (n) (loc : n ∈ names) : (target n).body.size ≤ 1 + (2*linesAt g n + extra n) := by
    have bound := (width_budget p ready cap bounds loc).2
    change (target n).body.size + 5 + 3*homesAt i g n ≤ 6 + 3*homesAt i g n + 2*linesAt g n + extra n at bound
    omega
  have enlarged := smaller (f:=fun n=>(target n).body.size) (g:=fun n=>1+(2*linesAt g n+extra n)) price
  rw [overhead,plus,times] at enlarged
  have nested : weight extra names ≤ helperCharge i g m :=
    Nat.le_trans (retained_cost p extra) (single_use p idx leaves _)
  unfold definitions
  rw [counted]
  change weight (fun n=>(target n).body.size) names ≤ names.length + 2*weight (linesAt g) names + helperCharge i g m
  omega

structure Shared (i : Input) (g : Graph) (m : Mode) (sym : Option String) (parts : Retained.Frames)
    (width : String→Nat) (out : Product) : Prop where
  ready : ReadyPlan i g m sym parts
  layout : out.declarations.toList = i.preamble.toList ++ definitions i g sym parts
  count : (generated i out).length ≤ (physical g).length
  frames : ∀ n ∈ retained i g parts, Width i g m parts n (width n)
  slots : weight width (retained i g parts) ≤ 2*chargedSlots i g
  rows : rowCount (generated i out) ≤ (retained i g parts).length + 2*retainedRows i g parts + helperCharge i g m

theorem Shared.total (p : Export.Prepared i g) (shared : Shared i g m sym parts width out) :
    rowCount (generated i out) ≤ 7*(physical g).length + 3*chargedSlots i g + 4*originals g := by
  have extra := helper_charge (i:=i) (g:=g) (m:=m)
  have billed : retainedRows i g parts ≤ originals g := retained_cost p _
  have scan := shared.rows
  have len := frames_le (parts:=parts) p
  omega

theorem shared_product (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (intervals : Intervals (plan i g m)) (fallback : (choose g i.entry m).selected = .shared)
    (delivered : produce i m sym = .ok out) : ∃ parts width, Shared i g m sym parts width out := by
  obtain ⟨parts,ready,layout⟩ := issued p delivered
  have same := generated_eq layout
  have leaves := folding_leaves p fallback
  have allowance := shared_plan p idx leaves
  obtain ⟨w,h⟩ := widths p ready allowance intervals
  refine ⟨parts,w,ready,layout,?_,fun n loc=>(h n loc).1,?_,?_⟩
  · rw [same,definitions,List.length_map]
    exact frames_le p
  · exact Nat.le_trans (smaller (g:=fun n=>(layer i g m n).slots) (fun n loc=>(h n loc).2)) (layer_slots p idx leaves)
  rw [same]
  exact layer_rows p idx leaves ready intervals

end ViveProofs.Cost.Inlining
