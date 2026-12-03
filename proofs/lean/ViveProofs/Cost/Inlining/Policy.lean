-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Frames

/-! Derive an allowance for recursive emission from the compiler’s two call-tree budgets and per-frame equations. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

open Export (Rates)
open Surface.CallPlan (expansions frameSlots instructions)

/-- The price of a subtree covers label expansion, copying and clearing
    each callee slot, and the fixed continuation code for each frame. -/
def scaled (cost : Rates) (counts : String → Nat) : Rates := fun n =>
  ⟨(cost n).slots,2*(cost n).lines + 3*(cost n).slots + 6*counts n⟩

theorem scaled_width (ctx : Context) (cost : Rates) (counts : String → Nat) (xs : List String) :
    weight (fun y => (fee ctx (scaled cost counts) y).slots) xs ≤ weight (fun y => (cost y).slots) xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [Worklist.weight_cons,Worklist.weight_cons]
    apply Nat.add_le_add _ ih
    unfold fee; split <;> simp [scaled]

theorem scaled_rows (ctx : Context) (cost : Rates) (counts : String → Nat) (xs : List String) :
    weight (fun y => (fee ctx (scaled cost counts) y).lines) xs ≤
      2*weight (fun y => (cost y).lines) xs + 3*weight (fun y => (cost y).slots) xs + 6*weight counts xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have le_ : (fee ctx (scaled cost counts) x).lines ≤ 2*(cost x).lines + 3*(cost x).slots + 6*counts x := by
      unfold fee; split <;> simp [scaled]
    simp only [Worklist.weight_cons]
    omega

theorem charges_frame (h : Export.Equations ds root names rate) (member : name ∈ names) (row : ds[name]? = some d) :
    let charged := Export.calls d.body.toList
    (rate name).slots = slots d (name == root) + weight (fun x => (rate x).slots) charged ∧
    (rate name).lines = d.body.size + weight (fun x => (rate x).lines) charged := by
  rw [h.assigns _ member,Export.frame,read_decl row]
  exact ⟨rfl,rfl⟩

theorem allows (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (normal : Export.Bare i.frameIndex)
    (small : Export.Small (Export.physicalCalls i) i.entry)
    (equations : Export.Equations g.decls i.entry g.physical.order.toList rate)
    (declared : ctx.declarations = g.decls) :
    Allowance ctx i.entry g.physical.order.toList (scaled rate (frames (Export.physicalCalls i) i.entry)) := by
  let count := frames (Export.physicalCalls i) i.entry
  constructor
  · intro n d x child member found calls selected
    rw [declared] at found
    have local_ := selected.2
    rw [declared] at local_
    exact p.call idx normal member (by simp [Std.HashMap.mem_iff_contains,Std.HashMap.contains_eq_isSome_getElem?,local_])
      (by rw [read_decl found]; exact calls)
  · intro n d member found
    rw [declared] at found
    have ⟨eq,_⟩ := charges_frame equations member found
    change _ ≤ (rate n).slots
    rw [eq]
    exact Nat.add_le_add_left (scaled_width ..) _
  intro n d member found
  rw [declared] at found
  obtain ⟨width,rows⟩ := charges_frame equations member found
  have leaves := (frames_fit p idx normal small member found).1
  have costs := scaled_rows ctx rate count (Export.calls d.body.toList)
  change _ ≤ 2*(rate n).lines + 3*(rate n).slots + 6*count n
  dsimp only [count] at costs ⊢
  omega

abbrev rowLimit := 2*instructions + 3*frameSlots + 6*expansions

structure Uniform (i : Input) (g : Graph) (rate : Rates) : Prop where
  allowed : ∀ ctx : Context, ctx.declarations = g.decls → Allowance ctx i.entry g.physical.order.toList rate
  within : ∀ x ∈ g.physical.order.toList, (rate x).slots ≤ frameSlots ∧ (rate x).lines ≤ rowLimit

theorem selected (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (normal : Export.Bare i.frameIndex)
    (chosen : (choose g i.entry mode).selected = .inline) : ∃ rate, Uniform i g rate := by
  obtain ⟨_,⟨_,small⟩,rate,eq⟩ := (Export.inline_iff p idx normal mode).mp chosen
  change Export.Equations i.frameIndex.declarations i.entry
    (Surface.CallPlan.analyze (Export.physicalCalls i) i.entry).order.toList rate at eq
  rw [←p.decls,←p.physical] at eq
  let count := frames (Export.physicalCalls i) i.entry
  refine ⟨scaled rate count,fun _ => allows p idx normal small eq,fun x hx => ?_⟩
  have fit := eq.fits x hx
  have reach : CallPlan.Reaches (Export.physicalCalls i) i.entry x := by
    rw [←CallPlan.reachable,←p.physical]
    exact hx
  have bound := (fits_tree small reach).2
  unfold Export.Fits at fit
  simp only [scaled,rowLimit]
  dsimp only [count]
  omega

end ViveProofs.Cost.Inlining
