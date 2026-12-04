-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Expansion.Termination
import ViveProofs.Cost.Inlining.Uses

/-! Supply evaluation prices using the optimizer’s source estimates for inlining and occurrence counts for automatic leaf folding. -/
namespace ViveProofs.Cost.Expansion

open Vive
open Vive.Source (Declaration Line)
open Vive.Surface.Export (Names)
open Vive.Surface.Export.Inlining
open Worklist (weight)

open Vive.Surface.Export (Input Graph choose)
open Inlining (plan physical localDecl descendants linesAt copies)
open Surface.CallPlan (Mode)

theorem limited (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (selected : (choose g i.entry m).selected = .inline) :
    ∃ frames lines, Prices (plan i g m) (physical g) frames lines ∧
      ∀ n ∈ physical g, frames n ≤ 128 ∧ lines n ≤ 8192 := by
  obtain ⟨small,rate,known⟩ := Inlining.receipts p idx selected
  let frames := Inlining.frames (Export.physicalCalls i) i.entry
  let lines := fun n => (rate n).lines
  let env := plan i g m
  have matched : env.declarations = g.decls := rfl
  have good : Inlining.Canonical env := fun _ mem _=>Inlining.normal_candidate p idx mem
  refine ⟨frames,lines,⟨fun use_=>Inlining.candidate p use_.1,?_,?_⟩,?_⟩
  · intro n d mem hit
    rw [Nat.add_comm]
    exact Inlining.billed p idx matched good small mem hit
  · intro n d mem found
    obtain ⟨prior,eq,usage⟩ := known.matches p idx matched good mem found
    have large : lines n = d.body.size + weight (fun x=>(prior x).lines) (Export.calls d.body.toList) := by
      unfold lines; rw [eq]; rfl
    rw [large]
    apply Nat.add_le_add_left (Inlining.smaller ?_)
    intro x at_
    unfold descendants
    split
    · rename_i take_
      rcases usage x at_ take_ with same | absent
      · simp [lines,same]
      simp [lines,absent]
    exact Nat.zero_le _
  intro n mem
  have ready := known.fits n mem
  rw [physical,p.physical,CallPlan.reachable] at mem
  exact ⟨(Inlining.fits_tree small mem).2,ready.2⟩

def layered (i : Input) (g : Graph) (m : Mode) (rate : String→Nat) n := rate n + copies i g m rate n
def calls (i : Input) (g : Graph) (m : Mode) := layered i g m (fun _=>1)
def lines (i : Input) (g : Graph) (m : Mode) := layered i g m (linesAt g)

theorem layer (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (leaves : Inlining.Leaves i g m) :
    Prices (plan i g m) (physical g) (calls i g m) (lines i g m) := by
  have last (f : String→Nat) : descendants (plan i g m) (layered i g m f) = Inlining.active i g m f := by
    funext x
    unfold descendants Inlining.active
    split
    · rename_i take_
      simp [layered,Inlining.terminal p idx leaves (Std.HashSet.mem_iff_contains.mpr take_)]
    rfl
  constructor
  · exact fun take_=>Inlining.candidate p take_.1
  · intro n d _ found
    change g.decls[n]? = some d at found
    rw [calls,last]
    simp only [layered,copies,Inlining.edges,localDecl,Inlining.read_decl found]
    exact Nat.le_refl _
  intro n d _ found
  change g.decls[n]? = some d at found
  rw [lines,last]
  simp only [layered,copies,linesAt,Inlining.edges,localDecl,Inlining.read_decl found]
  exact Nat.le_refl _

theorem budget (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (m : Mode) :
    ∃ fs ls, Prices (plan i g m) (physical g) fs ls := by
  by_cases inline_ : (choose g i.entry m).selected = .inline
  · obtain ⟨fs,ls,p,_⟩ := limited p idx inline_
    exact ⟨fs,ls,p⟩
  have shared : (choose g i.entry m).selected = .shared := by
    cases e : choose g i.entry m <;> simp [e,Surface.Export.Reason.selected] at inline_ ⊢
  exact ⟨_,_,layer p idx (Inlining.folding_leaves p shared)⟩

theorem single_copy (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex)
    (leaves : Inlining.Leaves i g m) (f : String→Nat) :
    weight (layered i g m f) (physical g) ≤ 2*weight f (physical g) := by
  have twice := Inlining.once_per_unit p idx leaves f
  unfold layered
  rw [Inlining.plus]; omega

end ViveProofs.Cost.Expansion
