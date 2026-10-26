import Vive.Values.IR
import Vive.Optimize.Flow

namespace Vive.Values.Conserved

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
structure Rule (e : Event) where
  premises : List Fact
  conclude : Fact
  sound : ∀ {s t}, e.permits s t → (∀ f ∈ premises, f.holds s) → conclude.holds t

private theorem inc_nat {a lim : UInt64} (h : a.toNat < lim.toNat) : (a + (1:UInt64)).toNat = a.toNat + 1 := by
  have := UInt64.toNat_lt lim
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by simp; omega)]
  rfl

private theorem shift_left (a b : UInt64) : a + 1 + b = a + b + 1 := by ac_rfl

private def incInput (c : Cursor) (isInput : c = .left ∨ c = .right) : List (Rule (.inc c)) :=
  [⟨[.balanced],.inputAhead,by
      intro s t step holds
      have eq := holds .balanced (by simp)
      rcases isInput with rfl | rfl <;> rw [step] <;>
        simp only [Fact.holds,Event.next,State.put,State.get] at eq ⊢ <;>
        rw [eq] <;> ac_rfl⟩,
   ⟨[.outputAhead],.balanced,by
      intro s t step holds
      have eq := holds .outputAhead (by simp)
      rcases isInput with rfl | rfl <;> rw [step] <;>
        simp only [Fact.holds,Event.next,State.put,State.get] at eq ⊢ <;>
        rw [eq] <;> ac_rfl⟩]

def Event.rules : (e : Event) → List (Rule e)
  | .start .left =>
    [⟨[],.leftStart,by intro s t step _; rw [step]; rfl⟩,
     ⟨[.fit],.leftBound,by intro s t step h; rw [step]; exact (h .fit (by simp)).1⟩]
  | .start .right =>
    [⟨[],.rightStart,by intro s t step _; rw [step]; rfl⟩,
     ⟨[],.rightLower,by intro s t step _; rw [step]; exact Nat.le_refl _⟩,
     ⟨[.fit],.rightBound,by intro s t step h; rw [step]; exact (h .fit (by simp)).2.1⟩]
  | .start .out => [⟨[],.outStart,by intro s t step _; rw [step]; rfl⟩]
  | .inc .left =>
    ⟨[.leftActive],.leftBound,by
      intro s t step h
      have active := h .leftActive (by simp)
      rw [step]; change (s.left+1).toNat ≤ s.middle.toNat
      rw [inc_nat active]; exact active⟩ :: incInput .left (Or.inl rfl)
  | .inc .right =>
    ⟨[.rightActive],.rightBound,by
      intro s t step h
      have active := h .rightActive (by simp)
      rw [step]; change (s.right+1).toNat ≤ s.stop.toNat
      rw [inc_nat active]; exact active⟩ ::
    ⟨[.rightActive,.rightLower],.rightLower,by
      intro s t step h
      have h1 := h .rightActive (by simp)
      have h2 : s.middle.toNat ≤ s.right.toNat := h .rightLower (by simp)
      rw [step]; change s.middle.toNat ≤ (s.right+1).toNat
      rw [inc_nat h1]; omega⟩ :: incInput .right (Or.inr rfl)
  | .inc .out =>
    [⟨[.balanced],.outputAhead,by
       intro s t step h; rw [step]
       change s.out + 1 + s.middle = s.left + s.right + 1
       rw [shift_left,h .balanced (by simp)]⟩,
     ⟨[.inputAhead],.balanced,by
       intro s t step h; rw [step]
       change s.out + 1 + s.middle = s.left + s.right
       rw [shift_left]; exact h .inputAhead (by simp)⟩]
  | .leftTest =>
    [⟨[],.leftActive,by intro s t step _; rw [step.1]; exact step.2⟩,
     ⟨[],.leftBound,by intro s t step _; rw [step.1]; exact Nat.le_of_lt step.2⟩]
  | .rightTest =>
    [⟨[],.rightActive,by intro s t step _; rw [step.1]; exact step.2⟩,
     ⟨[],.rightBound,by intro s t step _; rw [step.1]; exact Nat.le_of_lt step.2⟩]
  | _ => []

abbrev Facts := List Fact
def Valid (fs : Facts) (s : State) := ∀ f ∈ fs, f.holds s

private def startBalance (fs : Facts) :=
  if [Fact.leftStart,.rightStart,.outStart].all fs.contains then Fact.balanced :: fs else fs

private theorem startBalance_sound (good : Valid fs s) : Valid (startBalance fs) s := by
  unfold startBalance; split <;> rename_i ready
  · simp only [Valid,List.mem_cons,forall_eq_or_imp]; refine ⟨?_,good⟩
    have atStart : ∀ x ∈ [Fact.leftStart,.rightStart,.outStart], x.holds s :=
      fun x h => good x (List.contains_iff_mem.mp ((List.all_eq_true.mp ready) x h))
    change s.out + s.middle = s.left + s.right
    rw [show s.out = s.first from atStart .outStart (by simp),
        show s.left = s.first from atStart .leftStart (by simp),
        show s.right = s.middle from atStart .rightStart (by simp)]
  · exact good

private def allFacts : Facts :=
  [.fit,.leftStart,.rightStart,.outStart,.leftBound,.rightBound,.rightLower,
   .leftActive,.rightActive,.balanced,.outputAhead,.inputAhead]

def Event.apply (e : Event) (fs : Facts) : Facts :=
  startBalance (allFacts.filter fun f => (fs.contains f && e.keeps f) || e.rules.any fun r =>
    r.conclude == f && r.premises.all fs.contains)

theorem Event.apply_sound {e : Event} (good : Valid fs s) (step : e.permits s t) : Valid (e.apply fs) t := by
  apply startBalance_sound
  intro f member
  rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp member).2 with kept | added
  · obtain ⟨old,stays⟩ := Bool.and_eq_true_iff.mp kept
    exact e.keeps_sound stays step (good f (List.contains_iff_mem.mp old))
  · obtain ⟨r,_,derives⟩ := List.any_eq_true.mp added
    obtain ⟨eq,checked⟩ := Bool.and_eq_true_iff.mp derives
    rw [← beq_iff_eq.mp eq]
    exact r.sound step (fun a h => good a (List.contains_iff_mem.mp ((List.all_eq_true.mp checked) a h)))

def join (l r : Facts) := l.filter r.contains

theorem join_right (good : Valid r s) : Valid (join l r) s := fun f member =>
  good f (List.contains_iff_mem.mp (List.mem_filter.mp member).2)

def inside (fs : Facts) := [Fact.fit,.leftBound,.rightBound,.rightLower,.balanced].all fs.contains &&
  (fs.contains .leftActive || fs.contains .rightActive)

theorem inside_sound (good : Valid fs s) (hit : inside fs = true) : s.out.toNat < s.length := by
  obtain ⟨common,active⟩ := Bool.and_eq_true_iff.mp hit
  have all : ∀ f ∈ [Fact.fit,.leftBound,.rightBound,.rightLower,.balanced], f.holds s :=
    fun f h => good f (List.contains_iff_mem.mp ((List.all_eq_true.mp common) f h))
  apply Nat.lt_of_lt_of_le _ (all .fit (by simp)).2.2
  apply less_of_balance (all .balanced (by simp)) (all .leftBound (by simp))
    (all .rightBound (by simp)) (all .rightLower (by simp))
  rcases Bool.or_eq_true_iff.mp active with l | r
  · exact .inl (good _ (List.contains_iff_mem.mp l))
  · exact .inr (good _ (List.contains_iff_mem.mp r))

end Vive.Values.Conserved
