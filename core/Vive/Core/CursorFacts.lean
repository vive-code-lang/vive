import Vive.Core.IR.Program
import Vive.Analysis.FactRules

namespace Vive.Core.CursorBounds

/-- Observations of one backing transfer and an ordinary scalar induction.
    The scalar end and measured length remain distinct so admission composes
    with source comparisons instead of recognizing a collection algorithm. -/
structure State where
  sourceLength : Nat
  cursorLength : Nat
  read : Nat
  word : UInt64
  limit : UInt64
  length : UInt64

inductive Fact where
  | measured | sourceBound | cursorBound | readZero | wordZero | equal | ahead | active
  deriving DecidableEq, Inhabited

def Fact.holds (s : State) : Fact → Prop
  | .measured => s.length.toNat ≤ s.sourceLength
  | .sourceBound => s.limit.toNat ≤ s.sourceLength
  | .cursorBound => s.limit.toNat ≤ s.cursorLength
  | .readZero => s.read = 0
  | .wordZero => s.word = 0
  | .equal => s.read = s.word.toNat
  | .ahead => s.read = s.word.toNat + 1
  | .active => s.word.toNat < s.limit.toNat

inductive Event where
  | keep | forget | measure | opened | zero | next | increment | limitTest | test
  deriving DecidableEq

def Event.permits : Event → State → State → Prop
  | .keep, s, t => t = s
  | .forget, _, _ => True
  | .measure, s, t => t = {s with length := s.sourceLength.toUInt64}
  | .opened, s, t => t = {s with sourceLength := t.sourceLength, cursorLength := s.sourceLength, read := 0}
  | .zero, s, t => t = {s with word := 0}
  | .next, s, t => t = {s with read := s.read + 1}
  | .increment, s, t => t = {s with word := s.word + 1}
  | .limitTest, s, t => t = s ∧ s.limit.toNat < s.length.toNat
  | .test, s, t => t = s ∧ s.word.toNat < s.limit.toNat

def Event.keeps : Event → Fact → Bool
  | .forget, _ => false
  | .measure, .measured => false
  | .opened, .measured | .opened, .sourceBound | .opened, .cursorBound
  | .opened, .readZero | .opened, .equal | .opened, .ahead => false
  | .zero, .wordZero | .zero, .equal | .zero, .ahead | .zero, .active => false
  | .next, .readZero | .next, .equal | .next, .ahead => false
  | .increment, .wordZero | .increment, .equal | .increment, .ahead | .increment, .active => false
  | _, _ => true

theorem Event.keeps_sound {e : Event} {f : Fact} {s t : State}
    (stays : e.keeps f = true) (step : e.permits s t) (old : f.holds s) : f.holds t := by
  cases e with
  | forget => contradiction
  | limitTest | test => exact step.1 ▸ old
  | keep | measure | opened | zero | next | increment =>
    cases f <;> simp only [Event.keeps] at stays <;> try contradiction
    all_goals rw [step]; exact old

abbrev Rule (e : Event) := Analysis.FactRules.Rule Fact.holds e.permits

def Event.rules : (e : Event) → List (Rule e)
  | .measure => [⟨[], .measured, by
      intro s t step _; rw [step]; exact Nat.mod_le ..⟩]
  | .opened =>
    [⟨[], .readZero, by intro s t step _; rw [step]; rfl⟩,
     ⟨[.sourceBound], .cursorBound, by intro s t step h; rw [step]; exact h .sourceBound (by simp)⟩,
     ⟨[.wordZero], .equal, by
      intro s t step h; rw [step]; change 0 = s.word.toNat
      rw [show s.word = 0 from h .wordZero (by simp)]; rfl⟩]
  | .zero =>
    [⟨[], .wordZero, by intro s t step _; rw [step]; rfl⟩,
     ⟨[.readZero], .equal, by intro s t step h; rw [step]; exact h .readZero (by simp)⟩]
  | .next => [⟨[.equal], .ahead, by
      intro s t step h; rw [step]; change s.read + 1 = s.word.toNat + 1
      rw [show s.read = s.word.toNat from h .equal (by simp)]⟩]
  | .increment => [⟨[.ahead, .active], .equal, by
      intro s t step h; rw [step]
      have before : s.word.toNat < s.limit.toNat := h .active (by simp)
      have bound := UInt64.toNat_lt s.limit
      have fit : s.word.toNat + 1 < 2^64 := by omega
      change s.read = (s.word + 1).toNat
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simpa using fit)]
      exact h .ahead (by simp)⟩]
  | .limitTest => [⟨[.measured], .sourceBound, by
      intro s t step h; rw [step.1]
      exact Nat.le_trans (Nat.le_of_lt step.2) (h .measured (by simp))⟩]
  | .test => [⟨[], .active, by intro s t step _; rw [step.1]; exact step.2⟩]
  | _ => []

abbrev Facts := List Fact
def Valid (fs : Facts) (s : State) := ∀ f ∈ fs, f.holds s

private def allFacts : Facts :=
  [.measured, .sourceBound, .cursorBound, .readZero, .wordZero, .equal, .ahead, .active]

def Event.apply (e : Event) (fs : Facts) : Facts :=
  (Analysis.FactRules.transfer allFacts e.keeps e.rules fs)

theorem Event.apply_sound {e : Event} (good : Valid fs s) (step : e.permits s t) :
    Valid (e.apply fs) t := by
  exact Analysis.FactRules.transfer_sound e.keeps_sound good step

abbrev join (l r : Facts) := Analysis.FactRules.join l r

theorem join_right (good : Valid r s) : Valid (join l r) s := Analysis.FactRules.join_right good

def inside (fs : Facts) := [Fact.cursorBound, .equal, .active].all fs.contains

theorem inside_sound (good : Valid fs s) (hit : inside fs = true) : s.read < s.cursorLength := by
  have all : ∀ f ∈ [Fact.cursorBound, .equal, .active], f.holds s :=
    fun f h => good f (List.contains_iff_mem.mp ((List.all_eq_true.mp hit) f h))
  rw [show s.read = s.word.toNat from all .equal (by simp)]
  exact Nat.lt_of_lt_of_le (all .active (by simp)) (all .cursorBound (by simp))

end Vive.Core.CursorBounds
