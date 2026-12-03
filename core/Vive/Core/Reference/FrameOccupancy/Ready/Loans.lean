-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.FrameOccupancy.Ready.Materialization
import Vive.Core.Reference.FrameOccupancy.Ready.Operands

/-! Operands for lending scalar storage, comparing two views and
    synchronizing a writable loan with its original buffer. -/
namespace Vive.Core.Reference.FrameOccupancy.Composition

private theorem scalarLayout (same : layout [] ty = k) (scalar : k = .word ∨ k = .octet) :
    layout rs ty = k := by
  cases ty <;> try exact same
  case host ty => cases ty <;> exact same
  case named => rcases scalar with rfl | rfl <;> contradiction

def lends (row : Facts) (i : Nat) : Bool :=
  match row[i]!.kind with
  | some (.buffer t) | some (.reference (.buf t)) | some (.slice t) => layout [] t == .octet
  | _ => false

private theorem backing (xs : Array α) (first stop : Nat) : (xs.toSubarray first stop).array = xs := by
  unfold Array.toSubarray; split <;> split <;> rfl

theorem Matches.loanSource (seen : Matches rs args row slots) (ok : lends row i) :
    ∃ v cells, liveAt slots i = .ok v ∧ OctetSource v cells ∧ (∀ item ∈ cells.array, Shaped rs .octet item) := by
  unfold lends at ok
  split at ok <;> try contradiction
  all_goals
    have tag := scalarLayout (rs := rs) (eq_of_beq ok) (.inr rfl)
    obtain ⟨_,read,shape⟩ := seen.operand (.inr (by assumption))
    cases shape
  case' buffer => refine ⟨_,_,read,.buffer,?_⟩
  case' slice => refine ⟨_,_,read,.slice,?_⟩
  case' reference item => cases item; refine ⟨_,_,read,.shared,?_⟩
  all_goals rw [backing,←tag]; assumption

theorem Matches.loan (seen : Matches rs args row slots) (ok : lends row i) :
    ∃ pair, lendOctets slots m i = .ok pair := by
  obtain ⟨_,_,read,src,items⟩ := seen.loanSource ok
  obtain ⟨_,run,_⟩ := lendOctets_exact (m := m) read src items
  exact ⟨_,run⟩

def returnsLoan (row : Facts) (i j : Nat) (edit : Bool) : Prop :=
  row[i]!.fits .bytes ∧ row[j]!.present = some true ∧ (edit → (row[j]!.kind matches some (.buffer _)))

instance (row i j edit) : Decidable (returnsLoan row i j edit) := by unfold returnsLoan; infer_instance

private theorem allRange (r : Std.Range) (s : β) {f : Nat → β → Result (ForInStep β)}
    (take : ∀ i s, ∃ y, f i s = .ok y) : ∃ t, forIn r s f = .ok t := by
  rw [Std.Range.forIn_eq_forIn_range']
  exact traverseList _ s (fun i _ => take i)

private abbrev Regions := MProd (Array ByteArray) (Std.HashSet Nat)

theorem Matches.closeLoan (seen : Matches rs args row slots) (ok : returnsLoan row i j edit) :
    ∃ pair, returnOctets slots m i j edit = .ok pair := by
  obtain ⟨_,view⟩ := seen.byteView ok.1
  obtain ⟨value,root⟩ := seen.live ok.2.1
  cases edit
  case' true =>
    have buffer := ok.2.2 rfl
    split at buffer <;> try contradiction
    obtain ⟨_,got,shape⟩ := seen.operand (.inr (by assumption))
    cases Except.ok.inj (got.symm.trans root)
    cases shape
  all_goals
    simp only [returnOctets,view,root,bind,Except.bind,Bool.not_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,pure,Except.pure]
    split
    · generalize eq : (forIn (_ : Std.Range) _ _ : Result Regions) = result
      have success : ∃ t, result = .ok t := by
        rw [←eq]
        apply allRange
        intro _ _
        split <;> exact ⟨_,rfl⟩
      obtain ⟨⟨_,_⟩,rfl⟩ := success
      exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

private def wordSlice (row : Facts) (i : Nat) : Bool :=
  match row[i]!.kind with | some (.slice t) => layout [] t == .word | _ => false

def compares (row : Facts) (i j : Nat) : Prop :=
  (row[i]!.fits .bytes ∧ row[j]!.fits .bytes) ∨ (wordSlice row i ∧ wordSlice row j)

instance (row i j) : Decidable (compares row i j) := by unfold compares; infer_instance

private theorem readsWords (seen : Matches rs args row slots) (ok : wordSlice row i) :
    ∃ values xs lo hi, liveAt slots i = .ok (.slice xs lo hi) ∧ wordSliceValues slots i = .ok values := by
  unfold wordSlice at ok
  split at ok <;> try contradiction
  have tag := scalarLayout (rs := rs) (eq_of_beq ok) (.inl rfl)
  obtain ⟨_,read,shape⟩ := seen.operand (.inr (by assumption))
  cases shape with
  | @slice xs t lo hi items bounds =>
    have sub : readSlice slots i = .ok (xs.toSubarray lo hi) := by simp [readSlice,read,bind,Except.bind,pure,Except.pure]
    rw [tag] at items
    obtain ⟨_,run,_⟩ := wordSliceValues_exact (rs := rs) sub (by rw [backing]; exact items)
    exact ⟨_,_,_,_,read,run⟩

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
  · obtain ⟨_,_,_,_,read,x⟩ := readsWords seen left
    obtain ⟨_,_,_,_,_,y⟩ := readsWords seen right
    simp [equalViewValues,read,x,y,bind,Except.bind,pure,Except.pure]

end Vive.Core.Reference.FrameOccupancy.Composition
