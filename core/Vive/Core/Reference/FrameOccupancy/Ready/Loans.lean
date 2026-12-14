-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeBindings
import Vive.Core.Reference.FrameOccupancy.Ready.Materialization
import Vive.Core.Reference.FrameOccupancy.Ready.Operands

/-! Compare two views of scalar storage. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

private theorem allRange (r : Std.Range) (s : β) {f : Nat → β → Result (ForInStep β)}
    (take : ∀ i s, ∃ y, f i s = .ok y) : ∃ t, forIn r s f = .ok t := by
  rw [Std.Range.forIn_eq_forIn_range']
  exact traverseList _ s (fun i _ => take i)

def integerSlice (row : Facts) (i : Nat) : Bool :=
  match row[i]!.kind with | some (.slice t) => (Ty.slice t).isIntegerSlice | _ => false

def compares (row : Facts) (i j : Nat) : Prop :=
  (row[i]!.fits .bytes ∧ row[j]!.fits .bytes) ∨ (integerSlice row i ∧ integerSlice row j)

instance (row i j) : Decidable (compares row i j) := by unfold compares; infer_instance

private theorem readsIntegers (seen : Matches rs args row slots) (ok : integerSlice row i) :
    ∃ xs lo hi, liveAt slots i = .ok (.slice xs lo hi) := by
  unfold integerSlice at ok
  split at ok <;> try contradiction
  obtain ⟨_,read,shape⟩ := seen.operand (.inr (by assumption))
  cases shape
  exact ⟨_,_,_,read⟩

theorem Matches.compareViews (seen : Matches rs args row slots) (ok : compares row i j) :
    ∃ result, equalViewValues slots m i j = .ok result := by
  rcases ok with ⟨left,right⟩ | ⟨left,right⟩
  · obtain ⟨_,read,shape⟩ := seen.operand left
    obtain ⟨_,view⟩ := seen.byteView right
    cases shape
    simp only [equalViewValues,read,view,bind,Except.bind]
    split
    · exact ⟨_,rfl⟩
    · generalize eq : (forIn (_ : Std.Range) _ _ : Result (MProd (Option Bool) PUnit)) = outcome
      have success : ∃ result, outcome = .ok result := by
        rw [←eq]
        apply allRange
        intro _ _
        split <;> exact ⟨_,rfl⟩
      obtain ⟨⟨_ | _,_⟩,rfl⟩ := success <;> exact ⟨_,rfl⟩
  · obtain ⟨_,_,_,x⟩ := readsIntegers seen left
    obtain ⟨_,_,_,y⟩ := readsIntegers seen right
    simp [equalViewValues,readSlice,x,y,bind,Except.bind,pure,Except.pure]

end Vive.Core.Reference.FrameOccupancy.Composition
