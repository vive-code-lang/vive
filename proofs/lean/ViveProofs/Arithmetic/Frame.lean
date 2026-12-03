-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Rules
import Vive.Core.Reference.Machine

/-! Lift a local value invariant from one typed instruction to the
    annotation at its reached successor, including control-flow joins. -/

namespace ViveProofs.Arithmetic
open Vive.Core Vive.Core.Reference Vive.Core.Reference.Machine

/-- The concrete slots satisfy the specified relation at a statically
    reachable program counter. -/
def AtFrame (valid : Typing.Env → Typing.Frame → Slots → Prop)
    (p : Checked) (root : String) (notes : Typing.Notes) (f : Frame) : Prop :=
  Typing.Reached p root notes f.proc f.pc ∧ ∃ s, notes.point f.proc.decl.name f.pc = some s ∧
    valid (Typing.env p f.proc.decl notes.plan) s.frame f.slots

theorem holds_of_fits (fit : Typing.Fits g f t) (live : Typing.Holds t i true) :
    Typing.Holds f i true := by
  obtain ⟨s, found, occ⟩ := live
  have inside : i < f.size := by
    rw [fit.1, ← fit.2.1]
    exact (Array.getElem?_eq_some_iff.mp found).1
  refine ⟨f[i], getElem?_pos f i inside, ?_⟩
  have weak := fit.get i
  simp only [getElem?_pos f i inside, found, Option.getD_some] at weak
  rcases weak with same | ⟨_, rfl, _⟩ | ⟨reader, _, _, _⟩
  · rwa [same]
  · contradiction
  · cases e : f[i] <;> simp [e, Typing.reader, Typing.occupied] at reader ⊢

/-- The operand rules hold at a reachable instruction. A value relation
    preserved by the instruction and context weakening also holds at
    the selected continuation. -/
theorem AtFrame.instruction (typed : Typing.WellTyped p root notes)
    (atSite : AtFrame valid p root notes f)
    (site : f.proc.code[f.pc]? = some (.step op yes no))
    (weaken : ∀ {g a b slots}, valid g a slots → Typing.Fits g a b → valid g b slots) :
    let g := Typing.env p f.proc.decl notes.plan
    ∃ s, valid g s.frame f.slots ∧ Typing.HasOperands g op ∧
      Typing.Reads g (Typing.retire g s.frame op) op ∧
      ∀ {pc post slots}, Typing.Next g f.pc s (.step op yes no) pc post →
        valid g post.frame slots → AtFrame valid p root notes { f with pc, slots } := by
  obtain ⟨path, s, found, aligned⟩ := atSite
  obtain ⟨_, _, _, t, known, _, ins, here, _, instruction, flows⟩ := Typing.reachable_typed typed path
  cases Option.some.inj (known.symm.trans found)
  cases Option.some.inj (here.symm.trans site)
  cases instruction with
  | step operands reads =>
    refine ⟨s, aligned, operands, reads, fun edge after => ?_⟩
    obtain ⟨_, dest, point, fit, _⟩ := flows _ _ edge
    exact ⟨.next path site (by simpa only [found, Option.getD_some] using edge),
      dest, point, weaken after fit⟩

end ViveProofs.Arithmetic
