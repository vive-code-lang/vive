-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Source
import ViveProofs.Inference.Bodies.Occurrences.Operation

/-! Introducing the formal cells starts the row's
    binding map at the tokens of the source parameters.
    Parameter binding contributes no operand demands. -/
namespace ViveProofs.Inference.Bodies.Occurrences.Rows
open Vive.Surface Vive.Surface.Elaboration Unification

def slots (fs : List Formal) (σ : Assignment) := fs.map fun p => (p.1,σ p.2.1)

def load (fs : List (Token × Ty)) (base : Marks) := fs.foldl (fun prev p => (label p.1 p.2).write prev) base

theorem bound (ok : Parser.Reads (Group.bindAll fs) q a z) (σ) :
    tape z σ = tape q σ ∧ marks z σ = load (slots fs σ) (marks q σ) := by
  induction fs generalizing q with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨_,_,read,more⟩ := (Parser.reads_bind ..).mp ok
    have w := bind read σ
    obtain ⟨t,m⟩ := ih more
    refine ⟨?_,?_⟩
    · simpa [label] using t.trans w.tape
    · rw [m,w.marks]
      rfl

theorem starting (w : Work) (q ret σ) : marks (w.start ret q) σ = blank := by
  refine Marks.ext ?_ ?_ rfl
  · funext k
    simp [marks,Work.start,blank,Finalization.sites]
  · funext k
    simp [marks,Work.start,blank,Finalization.locals]

theorem loaded {w : Work} (ok : Parser.Reads (Group.bindAll fs) (w.start t q) a z) (σ) :
    tape z σ = tape q σ ∧ marks z σ = seeded (slots fs σ) := by
  obtain ⟨v,b⟩ := bound ok σ
  rw [starting] at b
  exact ⟨v,b⟩

end ViveProofs.Inference.Bodies.Occurrences.Rows
