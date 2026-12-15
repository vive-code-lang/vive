import Vive.Core.IR.Program
import Vive.Analysis.FactRules

namespace Vive.Core.Conserved

/-- Three cursors participate in one conservation law. The two input
    intervals meet at middle. The output counts consumed input elements. -/
inductive Cursor where | left | right | out
  deriving DecidableEq, Inhabited

structure State where
  first : UInt64
  middle : UInt64
  stop : UInt64
  length : Nat
  left : UInt64
  right : UInt64
  out : UInt64

def State.get (s : State) : Cursor → UInt64
  | .left => s.left | .right => s.right | .out => s.out

def State.put (s : State) : Cursor → UInt64 → State
  | .left,w => {s with left := w} | .right,w => {s with right := w} | .out,w => {s with out := w}

inductive Fact where
  | fit | leftStart | rightStart | outStart
  | leftBound | rightBound | rightLower | leftActive | rightActive
  | balanced | outputAhead | inputAhead
  deriving DecidableEq, Inhabited

def Fact.holds (s : State) : Fact → Prop
  | .fit => s.first.toNat ≤ s.middle.toNat ∧ s.middle.toNat ≤ s.stop.toNat ∧ s.stop.toNat ≤ s.length
  | .leftStart => s.left = s.first
  | .rightStart => s.right = s.middle
  | .outStart => s.out = s.first
  | .leftBound => s.left.toNat ≤ s.middle.toNat
  | .rightBound => s.right.toNat ≤ s.stop.toNat
  | .rightLower => s.middle.toNat ≤ s.right.toNat
  | .leftActive => s.left.toNat < s.middle.toNat
  | .rightActive => s.right.toNat < s.stop.toNat
  | .balanced => s.out + s.middle = s.left + s.right
  | .outputAhead => s.out + s.middle = s.left + s.right + 1
  | .inputAhead => s.out + s.middle + 1 = s.left + s.right

/-- The balance is an equality of machine words. The limits prove that
    left + (right - middle) has an ordinary mathematical value below stop. -/
theorem less_of_balance {out mid left right stop : UInt64}
    (balance : out + mid = left + right)
    (lo : left.toNat ≤ mid.toNat) (hi : right.toNat ≤ stop.toNat) (start : mid.toNat ≤ right.toNat)
    (progress : left.toNat < mid.toNat ∨ right.toNat < stop.toNat) : out.toNat < stop.toNat := by
  have same : out = left + (right - mid) := by
    calc out = (out + mid) - mid := (UInt64.add_sub_cancel ..).symm
      _ = (left + (right - mid)) + mid - mid := by rw [balance, UInt64.add_assoc,UInt64.sub_add_cancel]
      _ = left + (right - mid) := UInt64.add_sub_cancel ..
  have fit : left.toNat + (right.toNat - mid.toNat) < 2^64 := by have := UInt64.toNat_lt stop; omega
  rw [same,UInt64.toNat_add,UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr start),Nat.mod_eq_of_lt fit]
  omega

inductive Event where
  | keep | forget | start (c : Cursor) | inc (c : Cursor) | leftTest | rightTest
  deriving DecidableEq

def Event.next (s : State) : Event → State
  | .start c => s.put c (if c == .right then s.middle else s.first)
  | .inc c => s.put c (s.get c + 1)
  | _ => s

def Event.permits (e : Event) (s t : State) := match e with
  | .forget => True
  | .leftTest => t = s ∧ s.left.toNat < s.middle.toNat
  | .rightTest => t = s ∧ s.right.toNat < s.stop.toNat
  | _ => t = e.next s

private def Fact.uses : Fact → Cursor → Bool
  | .balanced,_ | .inputAhead,_ | .outputAhead,_ => true
  | .leftStart,.left | .leftBound,.left | .leftActive,.left => true
  | .rightStart,.right | .rightBound,.right | .rightLower,.right | .rightActive,.right => true
  | .outStart,.out => true
  | _,_ => false

def Event.keeps (e : Event) (f : Fact) := match e with
  | .forget => false
  | .start c | .inc c => !f.uses c
  | _ => true

private theorem holds_put {f : Fact} {c : Cursor} {s : State} {w : UInt64} (kept : f.uses c = false) (old : f.holds s) : f.holds (s.put c w) := by
  cases f <;> cases c <;> simp_all [Fact.uses,Fact.holds,State.put]

theorem Event.keeps_sound {e : Event} {f : Fact} {s t : State} (stays : e.keeps f = true) (step : e.permits s t)
    (old : f.holds s) : f.holds t := by
  cases e with
  | forget => contradiction
  | keep => exact step ▸ old
  | leftTest | rightTest => exact step.1 ▸ old
  | start c | inc c => rw [step]; exact holds_put (by simpa [Event.keeps] using stays) old

/-- Every generated implication carries its proof; only its premises and
    conclusion are present when the compiler runs. -/
abbrev Rule (e : Event) := Analysis.FactRules.Rule Fact.holds e.permits

/-- Bounds use natural indices. Balance implications hold modulo the word width. -/
def Event.rules (e : Event) : List (Rule e) := by
  refine match e with
    | .start .left => [⟨[],.leftStart,?_⟩, ⟨[.fit],.leftBound,?_⟩]
    | .start .right => [⟨[],.rightStart,?_⟩, ⟨[],.rightLower,?_⟩, ⟨[.fit],.rightBound,?_⟩]
    | .start .out => [⟨[],.outStart,?_⟩]
    | .inc .left =>
      [⟨[.leftActive],.leftBound,?_⟩, ⟨[.balanced],.inputAhead,?_⟩, ⟨[.outputAhead],.balanced,?_⟩]
    | .inc .right =>
      [⟨[.rightActive],.rightBound,?_⟩, ⟨[.rightActive,.rightLower],.rightLower,?_⟩,
       ⟨[.balanced],.inputAhead,?_⟩, ⟨[.outputAhead],.balanced,?_⟩]
    | .inc .out => [⟨[.balanced],.outputAhead,?_⟩, ⟨[.inputAhead],.balanced,?_⟩]
    | .leftTest => [⟨[],.leftActive,?_⟩, ⟨[],.leftBound,?_⟩]
    | .rightTest => [⟨[],.rightActive,?_⟩, ⟨[],.rightBound,?_⟩]
    | _ => []
  all_goals
    intro s t step h
    dsimp only [Event.permits] at step
    first | rw [step] | rw [step.1]
    have := UInt64.toNat_lt s.stop
    simp [Analysis.FactRules.Valid, Fact.holds, Event.next, State.get, State.put] at h ⊢
    all_goals first | omega | (rw [h]; ac_rfl) | (rw [← h]; ac_rfl)

abbrev Facts := List Fact
def Valid (fs : Facts) (s : State) := ∀ f ∈ fs, f.holds s

private def startBalance (fs : Facts) :=
  if [Fact.leftStart,.rightStart,.outStart].all fs.contains then fs.insert .balanced else fs

private theorem startBalance_sound (good : Valid fs s) : Valid (startBalance fs) s := by
  unfold startBalance; split <;> rename_i ready
  · simp only [Valid,List.mem_insert_iff,forall_eq_or_imp]; refine ⟨?_,good⟩
    have atStart := Analysis.FactRules.select good ready
    simp [Analysis.FactRules.Valid, Fact.holds] at atStart
    simp [Fact.holds,atStart]
  · exact good

def Event.apply (e : Event) (fs : Facts) : Facts :=
  match e with
  | .keep => startBalance fs
  | .forget => []
  | _ => startBalance (Analysis.FactRules.transfer e.keeps e.rules fs)

theorem Event.apply_sound {e : Event} (good : Valid fs s) (step : e.permits s t) :
    Valid (e.apply fs) t := by
  unfold Event.apply
  split
  · cases step; exact startBalance_sound good
  · simp [Valid]
  · apply startBalance_sound
    exact Analysis.FactRules.transfer_sound e.keeps_sound good step

abbrev join (l r : Facts) := Analysis.FactRules.join l r

theorem join_right (good : Valid r s) : Valid (join l r) s := Analysis.FactRules.join_right good

def inside (fs : Facts) := [Fact.fit,.leftBound,.rightBound,.rightLower,.balanced].all fs.contains &&
  (fs.contains .leftActive || fs.contains .rightActive)

theorem inside_sound (good : Valid fs s) (hit : inside fs = true) : s.out.toNat < s.length := by
  obtain ⟨common,active⟩ := Bool.and_eq_true_iff.mp hit
  have all := Analysis.FactRules.select good common
  simp [Analysis.FactRules.Valid, Fact.holds] at all
  obtain ⟨fit,left,right,lower,balanced⟩ := all
  apply Nat.lt_of_lt_of_le _ fit.2.2
  apply less_of_balance balanced left right lower
  rcases Bool.or_eq_true_iff.mp active with l | r
  · exact .inl (good _ (List.contains_iff_mem.mp l))
  · exact .inr (good _ (List.contains_iff_mem.mp r))

end Vive.Core.Conserved
