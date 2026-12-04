-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Naming.Expansion
import ViveProofs.Cost.Inlining.Uses

/-! Each expanded frame pays for its original labels and slots plus four continuation labels. -/
namespace ViveProofs.Cost.Naming

open Vive Vive.Surface.NameSupply

open Vive.Source (Declaration)
open Vive.Surface.Export
open Inlining (plan physical localDecl slots descendants)
open Worklist (weight)

def scale (rate : Export.Rates) (frames : String→Nat) (n : String) :=
  (rate n).slots + (rate n).lines + 4*frames n

theorem measured (frames : String → Nat) (h : Inlining.Matches ctx cost prior xs) :
    weight (descendants ctx (scale cost frames)) xs ≤ weight (fun y=>(prior y).slots) xs +
      weight (fun y=>(prior y).lines) xs + 4*weight (descendants ctx frames) xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have past := ih (List.forall_mem_cons.mp h).2
    have bound : descendants ctx (scale cost frames) x ≤ (prior x).slots + (prior x).lines + 4*descendants ctx frames x := by
      by_cases flag : ctx.selected.contains x
      · rcases h _ List.mem_cons_self flag with eq | eq <;> simp [descendants,scale,eq,flag]
      simp [descendants,flag]
    simp only [Worklist.weight_cons]; omega

abbrev limit := Surface.CallPlan.frameSlots + Surface.CallPlan.instructions + 4*Surface.CallPlan.expansions

theorem scaled (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (selected : (choose g i.entry m).selected = .inline) :
    ∃ price, Prices (plan i g m) i.entry (physical g) price ∧ ∀ n ∈ physical g, price n ≤ limit := by
  obtain ⟨small,rate,known⟩ := Inlining.receipts p idx selected
  let frames := Inlining.frames (Export.physicalCalls i) i.entry
  let price := scale rate frames
  let env := plan i g m
  have eq : env.declarations = g.decls := rfl
  have canonical : Inlining.Canonical env := fun _ mem _=>Inlining.normal_candidate p idx mem
  refine ⟨price,⟨fun _ _ _ take=>Inlining.candidate p take.1,?_⟩,?_⟩
  · intro n d mem here
    obtain ⟨prior,e,usage⟩ := known.matches p idx eq canonical mem here
    have count := Inlining.billed p idx eq canonical small mem (eq ▸ here)
    have costs := measured frames usage
    have a : (rate n).slots = slots d (n == i.entry) + weight (fun y=>(prior y).slots) (Export.calls d.body.toList) := by rw [e]; rfl
    have b : (rate n).lines = d.body.size + weight (fun y=>(prior y).lines) (Export.calls d.body.toList) := by rw [e]; rfl
    change _ ≤ (rate n).slots + (rate n).lines + 4*frames n
    dsimp only [price,frames,env] at costs count ⊢
    omega
  intro n mem
  have home := known.fits n mem
  rw [physical,p.physical,CallPlan.reachable] at mem
  have full := (Inlining.fits_tree small mem).2
  unfold price scale frames limit
  unfold Export.Fits at home
  omega

def unit (i : Input) (g : Graph) (n : String) := 4 + Inlining.homesAt i g n + Inlining.linesAt g n
def foldedPrice (i : Input) (g : Graph) (m : Surface.CallPlan.Mode) (n : String) :=
  unit i g n + Inlining.copies i g m (unit i g) n

theorem folded_price (p : Export.Prepared i g) (idx : Export.Indexed i.frameIndex) (leaves : Inlining.Leaves i g m) :
    Prices (plan i g m) i.entry (physical g) (foldedPrice i g m) := by
  refine ⟨fun _ _ _ take=>Inlining.candidate p take.1,?_⟩
  intro n d mem hit
  have fees : descendants (plan i g m) (foldedPrice i g m) = Inlining.active i g m (unit i g) := by
    funext x
    unfold descendants Inlining.active
    split
    · rename_i flag
      simp [foldedPrice,Inlining.terminal p idx leaves (Std.HashSet.mem_iff_contains.mpr flag)]
    rfl
  change g.decls[n]? = some d at hit
  rw [fees]
  simp only [foldedPrice,unit,Inlining.homesAt,Inlining.linesAt,localDecl,Inlining.copies,Inlining.edges,Inlining.read_decl hit]
  exact Nat.le_refl _

end ViveProofs.Cost.Naming
