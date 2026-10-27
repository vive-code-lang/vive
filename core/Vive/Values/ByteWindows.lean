import Vive.Values.ByteCalls
import Vive.Values.Span

namespace Vive.Values.ByteRanges.Window
open Vive.Memory

/-- No physical address calculation is needed for an empty child. -/
def child (p : View) (off n : UInt64) (m : Mode) : View :=
  ⟨if n = 0 then p.base else p.base + off, n, m⟩

theorem window_reborrows {p : View} {off n : UInt64} {m : Mode}
    (valid : p.fits) (bounds : off ≤ p.size ∧ n ≤ p.size - off) (perm : p.loan.grants m) :
    (child p off n m).fits ∧ (child p off n m).loan.reborrow p.loan := by
  have fits := Vive.Values.Span.guard_agrees off n p.size |>.mp bounds
  by_cases empty : n = 0
  · subst n
    refine ⟨Or.inl rfl, ?_, perm⟩
    simp [child, View.loan, Span.within]
  · have positive : 0 < n.toNat := by
      have : n.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using empty
      omega
    have nonempty : p.size ≠ 0 := by
      intro zero
      rw [zero] at fits
      simp at fits
      omega
    obtain ⟨base,top⟩ := valid.resolve_left nonempty
    have addr : p.base.toNat + off.toNat < UInt64.size := by omega
    have address : (p.base + off).toNat = p.base.toNat + off.toNat := by
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt addr]
    have positiveBase : 0 < p.base.toNat := by
      have : p.base.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using base
      omega
    constructor
    · apply Or.inr
      simp only [child, empty, if_false]
      constructor
      · intro bad
        rw [bad] at address
        simp at address
        omega
      · omega
    · refine ⟨?_,perm⟩
      simp only [child,empty,if_false,View.loan,Span.within,address]
      exact ⟨trivial, by omega, by omega⟩

/-- Existing compatible full loans remain compatible after independent narrowing. -/
theorem pair_compatible {a b : View} (old : a.loan.compatible b.loan)
    (av : a.fits) (bv : b.fits) (ab : ai ≤ a.size ∧ an ≤ a.size - ai)
    (bb : bi ≤ b.size ∧ bn ≤ b.size - bi) (ap : a.loan.grants am) (bp : b.loan.grants bm) :
    (child a ai an am).loan.compatible (child b bi bn bm).loan :=
  Loan.compatible_reborrow old (window_reborrows av ab ap).2 (window_reborrows bv bb bp).2
/-- Apply this to the whole formal loans admitted by `checked_call_loans`.
    It also covers two shared reads taken from the same writable actual. -/
theorem checked_pair {a b : View} {x y : Mode}
    (whole : ({a with mode := x} : View).loan.compatible ({b with mode := y} : View).loan)
    (av : a.fits) (bv : b.fits) (ab : ai ≤ a.size ∧ an ≤ a.size - ai)
    (bb : bi ≤ b.size ∧ bn ≤ b.size - bi) :
    (child a ai an x).loan.compatible (child b bi bn y).loan := by
  have same (p : View) (m : Mode) : ({p with mode := m} : View).loan.grants m := by
    cases m <;> simp [View.loan, Loan.grants]
  exact pair_compatible (a := {a with mode := x}) (b := {b with mode := y}) whole av bv ab bb (same a x) (same b y)

/-- For a nonempty admitted window, translating a relative offset to the
    host address does not wrap. Empty windows keep the parent's pointer. -/
private theorem child_start {p : View} (valid : p.fits) {off n : UInt64}
    (bounds : off ≤ p.size ∧ n ≤ p.size - off) (hn : n ≠ 0) (mode : Mode) :
    (child p off n mode).base.toNat = p.base.toNat + off.toNat := by
  have fits := (Vive.Values.Span.guard_agrees off n p.size).mp bounds
  have pos : n.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using hn
  have nonempty : p.size ≠ 0 := by
    intro h
    rw [h] at fits
    simp at fits
    omega
  have top := (valid.resolve_left nonempty).2
  have address : p.base.toNat + off.toNat < UInt64.size := by omega
  simp only [child, hn, if_false, UInt64.toNat_add, Nat.mod_eq_of_lt address]

/-- Two positions admitted by the projected-call checker may simultaneously
    reborrow one parent. The descriptor bounds are the emitter's existing
    preflight conditions, checked before either callee can access the bytes. -/
theorem checked_siblings {d : Proc} {args : List WindowActual} {a b : WindowActual}
    (ok : checkWindowArgs d args = .ok ()) (pair : List.Sublist [a,b] args) (same : a.slot = b.slot)
    (atA : a.window = some ⟨i, .lit ai, .lit an⟩) (atB : b.window = some ⟨j, .lit bi, .lit bn⟩)
    (fa : a.formal = byteTy x) (fb : b.formal = byteTy y) {p : View} (valid : p.fits)
    (ab : ai ≤ p.size ∧ an ≤ p.size - ai) (bb : bi ≤ p.size ∧ bn ≤ p.size - bi) :
    (child p ai an x).loan.compatible (child p bi bn y).loan := by
  have allowed := List.pairwise_iff_forall_sublist.mp (checkWindowArgs_pairs ok) pair
  have policy : (x = .read ∧ y = .read) ∨
      (an = 0 ∨ bn = 0 ∨ ai.toNat + an.toNat ≤ bi.toNat ∨ bi.toNat + bn.toNat ≤ ai.toNat) := by
    cases x <;> cases y <;>
      simp [WindowActual.compatible, same, fa, fb, byteTy, Ty.isByteView, Ty.isScalar,
        atA, atB, literalWindowsApart] at allowed ⊢ <;> assumption
  rcases policy with read | apart
  · exact Or.inr read
  apply Or.inl
  by_cases za : an = 0
  · simp [View.loan, Span.disjoint, child, za]
  by_cases zb : bn = 0
  · simp [View.loan, Span.disjoint, child, zb]
  have left := child_start valid ab za x
  have right := child_start valid bb zb y
  change (0 : Nat) ≠ 0 ∨ an.toNat = 0 ∨ bn.toNat = 0 ∨
    (child p ai an x).base.toNat + an.toNat ≤ (child p bi bn y).base.toNat ∨
    (child p bi bn y).base.toNat + bn.toNat ≤ (child p ai an x).base.toNat
  simp only [left, right]
  rcases apart with zero | zero | order | order
  · exact (za zero).elim
  · exact (zb zero).elim
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))

end Vive.Values.ByteRanges.Window
