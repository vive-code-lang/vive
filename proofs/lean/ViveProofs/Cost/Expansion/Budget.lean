-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Expansion.Depth

/-! Every materialization has a unique finite work measure. Source cost tables bound full inlining and single-use sharing including refused calls. -/
namespace ViveProofs.Cost.Expansion

open Vive
open Vive.Source (Declaration Line)
open Vive.Surface.Export (Names)
open Vive.Surface.Export.Inlining
open Worklist (weight)

open Vive.Surface.Export (Input Graph choose)
open Inlining (plan physical localDecl)
open Surface.CallPlan (Mode)

abbrev Meter := String→Work

def Traced (i : Input) (g : Graph) (m : Mode) (named : Bool) (meter : Meter) :=
  ∀ n, FrameRun (plan i g m) i.entry named n (meter n) (Surface.Export.Retained.frame (plan i g m) i.entry named n)

def Measured (g : Graph) (fs ls : String→Nat) (table : Meter) :=
  ∀ n ∈ physical g, Paid (table n) (localDecl g n) (fs n) (ls n)

theorem tabulated (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (cost : Prices (plan i g m) (physical g) fs ls) (valid : Inlining.Intervals (plan i g m)) (named : Bool) :
    ∃ tally, Traced i g m named tally ∧ Measured g fs ls tally := by
  let env := plan i g m
  have each (n : String) : ∃ w, FrameRun env i.entry named n w (Surface.Export.Retained.frame env i.entry named n) ∧
      (n ∈ physical g → Paid w (localDecl g n) (fs n) (ls n)) := by
    by_cases kept : n ∈ physical g
    · have here : n ∈ env.declarations := by
        change n ∈ g.decls
        rw [p.decls]; exact p.reached idx kept
      obtain ⟨w,made,paid⟩ := at_name cost valid kept here i.entry named
      exact ⟨w,made,fun _=>paid⟩
    obtain ⟨w,made,_⟩ := (cost.any valid (env.declarations.get! n)).frame i.entry named
    exact ⟨w,made,fun h=>(kept h).elim⟩
  exact ⟨fun n=>Classical.choose (each n),fun n=>(Classical.choose_spec (each n)).1,fun n=>(Classical.choose_spec (each n)).2⟩

theorem Traced.unique (a : Traced i g m named x) (b : Traced i g m named y) : x = y :=
  funext fun n => ((a n).unique (b n)).1

structure Shared (g : Graph) (meter : Meter) : Prop where
  depth : ∀ n, (meter n).depth ≤ 2
  frames : weight (fun n=>(meter n).frames) (physical g) ≤ 2*(physical g).length
  inputs : weight (fun n=>(meter n).inputs) (physical g) ≤ 2*Inlining.originals g
  prepared : weight (fun n=>(meter n).prepared) (physical g) ≤ 2*Inlining.originals g
  screened : weight (fun n=>(meter n).screened) (physical g) ≤ Inlining.originals g

theorem gathered (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (leaves : Inlining.Leaves i g m)
    (valid : Inlining.Intervals (plan i g m)) (t : Traced i g m named meter)
    (paid : Measured g (calls i g m) (lines i g m) meter) : Shared g meter := by
  have raw := single_copy p idx leaves (Inlining.linesAt g)
  have count := single_copy p idx leaves (fun _=>1)
  rw [Worklist.weight_one] at count
  have size : weight (fun n=>(meter n).inputs) (physical g) ≤ 2*Inlining.originals g :=
    Nat.le_trans (Inlining.smaller (fun x hx=>(paid x hx).size)) raw
  have compare : weight (fun n=>(meter n).screened) (physical g) ≤
      weight (Inlining.copies i g m (Inlining.linesAt g)) (physical g) := by
    apply Inlining.smaller
    intro x mem
    have left := (paid x mem).screened
    change (meter x).screened + Inlining.linesAt g x ≤ Inlining.linesAt g x + Inlining.copies i g m (Inlining.linesAt g) x at left
    change (meter x).screened ≤ _
    omega
  exact ⟨fun x=>leaf_depth p idx leaves valid (t x),
    Nat.le_trans (Inlining.smaller (fun x h=>(paid x h).count)) count,size,
    Nat.le_trans (Inlining.smaller (fun x h=>(paid x h).queries)) size,
    Nat.le_trans compare (Inlining.once_per_unit p idx leaves _)⟩

abbrev Inline (g : Graph) := Measured g (fun _=>128) (fun _=>8192)

def Limit (i : Input) (g : Graph) (m : Mode) (meter : Meter) :=
  if (choose g i.entry m).selected == .inline then Inline g meter else Shared g meter

theorem metered (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (valid : Inlining.Intervals (plan i g m)) (named : Bool) :
    ∃ table, Traced i g m named table ∧ Limit i g m table := by
  by_cases picked : (choose g i.entry m).selected = .inline
  · obtain ⟨fs,ls,cost,small⟩ := limited p idx picked
    obtain ⟨table,runs,bounds⟩ := tabulated p idx cost valid named
    refine ⟨table,runs,?_⟩
    unfold Limit; rw [picked]
    exact fun n mem=>(bounds n mem).le (small n mem).1 (small n mem).2
  have shared : (choose g i.entry m).selected = .shared := by
    cases e : choose g i.entry m <;> simp [e,Surface.Export.Reason.selected] at picked ⊢
  have leaves := Inlining.folding_leaves p shared
  obtain ⟨table,runs,bounds⟩ := tabulated p idx (layer p idx leaves) valid named
  refine ⟨table,runs,?_⟩
  unfold Limit; rw [shared]
  exact gathered p idx leaves valid runs bounds

theorem Inline.bounds (budget : Inline g meter) (mem : n ∈ physical g) :
    (meter n).frames ≤ 128 ∧ (meter n).depth ≤ 128 ∧ (meter n).inputs ≤ 8192 ∧
      (meter n).prepared ≤ 8192 ∧ (meter n).screened + (localDecl g n).body.size ≤ 8192 := by
  obtain ⟨a,b,c,d,e⟩ := budget n mem
  exact ⟨b,Nat.le_trans a b,d,Nat.le_trans c d,e⟩

end ViveProofs.Cost.Expansion
