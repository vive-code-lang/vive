-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Cost.Inlining.Shared
import ViveProofs.Cost.Inlining.Source

/-! The production exporter has a body-size bound for every mode and every successful output. -/
namespace ViveProofs.Cost.Inlining

open Vive Vive.Source Vive.Surface.Export Vive.Surface.Export.Inlining
open Worklist (weight)

open Surface.CallPlan (Mode)

variable {parts : Retained.Frames}

theorem plain_size (p : Export.Prepared i g) (ready : ReadyPlan i g m sym parts)
    (off : (plan i g m).selected.isEmpty) (where_ : n ∈ retained i g parts) :
    (publicBody i g sym parts n).body.size = linesAt g n := by
  obtain ⟨_,d,raw,k,hit,found,mat⟩ := placement p ready where_
  have copied : raw.body = renamed d (plan i g m).symbols := by
    generalize raw.body = rows at mat ⊢
    cases mat with
    | plain _ => rfl
    | inlined active _ => rw [off] at active; contradiction
  rw [public_size found,copied]
  simp only [renamed,Array.size_map,linesAt,localDecl,read_decl hit]

theorem no_copies (p : Export.Prepared i g) (ready : ReadyPlan i g m sym parts) (off : (plan i g m).selected.isEmpty) :
    rowCount (definitions i g sym parts) = weight (linesAt g) (retained i g parts) := by
  rw [definitions,counted]
  have same := fun (n) (mem : n ∈ retained i g parts)=>plain_size p ready off mem
  exact Nat.le_antisymm (smaller (fun x h=>Nat.le_of_eq (same x h))) (smaller (fun x h=>Nat.le_of_eq (same x h).symm))

theorem unexpanded (p : Export.Prepared i g) (delivered : produce i m sym = .ok out)
    (off : (plan i g m).selected.isEmpty) : rowCount (generated i out) ≤ originals g := by
  obtain ⟨parts,ready,layout⟩ := issued p delivered
  rw [generated_eq layout,no_copies p ready off]
  exact retained_cost p _

theorem no_candidates (shared : (choose g i.entry m).selected = .shared)
    (plain : (choose g i.entry m).foldLeaves m = false) : (plan i g m).selected.isEmpty := by
  have comp : (Mode.shared == Mode.inline) = false := by decide
  simp [plan,context,shared,plain,inlineCandidates,comp]

theorem requested_shared (p : Export.Prepared i g) (ok : produce i .shared sym = .ok out) :
    rowCount (generated i out) ≤ originals g :=
  unexpanded p ok (no_candidates rfl rfl)

theorem source_modes (built : Surface.Program.exportInputs p keys dir = .ok i)
    (delivered : produce i m sym = .ok out) :
    ∃ g parts, Export.Prepared i g ∧
      (((choose g i.entry m).selected = .inline ∧ Bounds i g m sym parts out) ∨
       ((choose g i.entry m).selected = .shared ∧ ∃ width, Shared i g m sym parts width out)) := by
  obtain ⟨g,_,prep,_⟩ := (product ..).mp delivered
  have inputs_ := inputs built
  by_cases chosen : (choose g i.entry m).selected = .inline
  · obtain ⟨f,h⟩ := inline_product prep inputs_.indexed inputs_.ranges chosen delivered
    exact ⟨g,f,prep,.inl ⟨chosen,h⟩⟩
  have fallback : (choose g i.entry m).selected = .shared := by
    cases e : choose g i.entry m <;> simp [e,Reason.selected] at chosen ⊢
  obtain ⟨parts,w,h⟩ := shared_product prep inputs_.indexed inputs_.ranges fallback delivered
  exact ⟨g,parts,prep,.inr ⟨fallback,w,h⟩⟩

def limit (i : Input) (g : Graph) (m : Mode) :=
  if (plan i g m).selected.isEmpty then originals g
  else if (choose g i.entry m).selected == .inline then 128*17915
  else 7*(physical g).length + 3*chargedSlots i g + 4*originals g

/-- Count body rows after the original preamble. Pure sharing preserves
    each retained body’s length. Full expansion has a fixed budget.
    Automatic leaf folding grows linearly in the reachable input. -/
theorem source_limit (built : Surface.Program.exportInputs p keys dir = .ok i)
    (delivered : produce i m sym = .ok out) :
    ∃ g, buildGraph i = .ok g ∧ rowCount (generated i out) ≤ limit i g m := by
  obtain ⟨g,parts,prep,measure⟩ := source_modes built delivered
  refine ⟨g,(Export.prepares ..).mpr prep,?_⟩
  unfold limit
  split
  · exact unexpanded prep delivered (by assumption)
  rcases measure with ⟨sel,h⟩ | ⟨sel,_,h⟩
  · rw [sel]; exact h.lines.2
  rw [sel]; exact h.total prep

end ViveProofs.Cost.Inlining
