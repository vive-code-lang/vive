import Vive.Core.ByteCalls
import Vive.Core.Reference.Operands
import Vive.Core.Span

namespace Vive.Core.ByteRanges.Window
open Vive.Memory Reference

/-- No physical address calculation is needed for an empty child. -/
def child (p : View) (off n : UInt64) (m : Mode) : View :=
  ⟨if n = 0 then p.base else p.base + off, n, m⟩

theorem window_reborrows {p : View} {off n : UInt64} {m : Mode}
    (valid : p.fits) (bounds : off ≤ p.size ∧ n ≤ p.size - off) (perm : p.loan.grants m) :
    (child p off n m).fits ∧ (child p off n m).loan.reborrow p.loan := by
  have fits := Vive.Core.Span.guard_agrees off n p.size |>.mp bounds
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
  have fits := (Vive.Core.Span.guard_agrees off n p.size).mp bounds
  have pos : n.toNat ≠ 0 := by simpa [← UInt64.toNat_inj] using hn
  have nonempty : p.size ≠ 0 := by
    intro h
    rw [h] at fits
    simp at fits
    omega
  have top := (valid.resolve_left nonempty).2
  have address : p.base.toNat + off.toNat < UInt64.size := by omega
  simp only [child, hn, if_false, UInt64.toNat_add, Nat.mod_eq_of_lt address]

theorem before_sound (known : windowBefore start count next = true)
    (ra : readArg slots start = .ok a) (rn : readArg slots count = .ok n)
    (rb : readArg slots next = .ok b) : a.toNat + n.toNat ≤ b.toNat := by
  simp only [windowBefore, Bool.or_eq_true, decide_eq_true_eq] at known
  rcases known with ⟨rfl, rfl⟩ | literal
  · have ha : (0 : UInt64) = a := Except.ok.inj ra
    have hn := Except.ok.inj (rn.symm.trans rb)
    simp [← ha, hn]
  · cases start <;> cases count <;> cases next <;>
      simp_all [readArg, pure, Except.pure]

/-- An omitted prefix preflight is implied by a retained guard on the same
    actual. Both read their expressions in the untouched caller frame. -/
theorem supplied_guard {w : CallWindow} {args : List Nat} {windows : List CallWindow}
    (skip : w.needsBounds args windows = false) :
    ∃ v ∈ windows, args[v.position]? = args[w.position]? ∧ v.needsBounds args windows = true ∧
      ∀ {slots : Slots} {start n atPos cap : UInt64},
        readArg slots w.start = .ok start → readArg slots w.count = .ok n →
        readArg slots v.start = .ok atPos → atPos ≤ cap → start ≤ cap ∧ n ≤ cap - start := by
  by_cases zero : w.start = .lit 0
  · cases parent : args[w.position]? with
    | none => simp [CallWindow.needsBounds, zero, parent] at skip
    | some i =>
      have found := List.any_eq_true.mp (show windows.any (fun v =>
        args[v.position]? == some i && v.start == w.count && v.start != .lit 0) = true by
        simpa [CallWindow.needsBounds, zero, parent] using skip)
      obtain ⟨v, member, matching⟩ := found
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at matching
      obtain ⟨⟨sameParent, sameStart⟩, nonzero⟩ := matching
      refine ⟨v, member, sameParent, by simp [CallWindow.needsBounds, nonzero], ?_⟩
      intro slots start n atPos cap rs rn rv bound
      rw [zero] at rs
      rw [sameStart, rn] at rv
      have hs : (0 : UInt64) = start := Except.ok.inj rs
      simpa [← hs, Except.ok.inj rv] using (show (0 : UInt64) ≤ cap ∧ atPos ≤ cap from ⟨by simp, bound⟩)
  · simp [CallWindow.needsBounds, zero] at skip

/-- A statically empty window shares no byte with a whole view in either argument order. -/
theorem empty_whole {w : CallWindow} {slots : Slots} {n off : UInt64} (parent whole : View) (mode : Mode)
    (admitted : windowsApart (some w) none = true ∨ windowsApart none (some w) = true)
    (count : readArg slots w.count = .ok n) :
    (child parent off n mode).loan.compatible whole.loan ∧
      whole.loan.compatible (child parent off n mode).loan := by
  have zero : w.count = .lit 0 := by simpa [windowsApart] using admitted
  rw [zero] at count
  have value : (0 : UInt64) = n := Except.ok.inj count
  subst n
  constructor <;> apply Or.inl <;> simp [child, View.loan, Span.disjoint]

/-- Two positions admitted by the projected-call checker may simultaneously
    reborrow one parent. The descriptor bounds are the emitter's existing
    preflight conditions, checked before either callee can access the bytes. -/
theorem checked_siblings {d : Proc} {args : List WindowActual} {a b : WindowActual}
    (ok : checkWindowArgs (.ofProc d) args = .ok ()) (pair : List.Sublist [a,b] args) (same : a.slot = b.slot)
    (atA : a.window = some wa) (atB : b.window = some wb)
    (ra : readArg slots wa.start = .ok ai) (rn : readArg slots wa.count = .ok an)
    (rb : readArg slots wb.start = .ok bi) (rm : readArg slots wb.count = .ok bn)
    (fa : a.formal.isOctetView) (fb : b.formal.isOctetView) {p : View} (valid : p.fits)
    (ab : ai ≤ p.size ∧ an ≤ p.size - ai) (bb : bi ≤ p.size ∧ bn ≤ p.size - bi) :
    (child p ai an (access a.formal)).loan.compatible (child p bi bn (access b.formal)).loan := by
  let x := access a.formal
  let y := access b.formal
  have allowed := List.pairwise_iff_forall_sublist.mp (checkWindowArgs_pairs ok) pair
  have policy : (x = .read ∧ y = .read) ∨ windowsApart (some wa) (some wb) = true := by
    obtain ⟨view,scalar⟩ := octet_access fa
    simpa [WindowActual.compatible,same,view,scalar,(octet_access fb).1,atA,atB,x,y,access] using allowed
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
  simp only [windowsApart, Bool.or_eq_true, decide_eq_true_eq] at apart
  rcases apart with ((zero | zero) | order) | order
  · rw [zero] at rn
    exact (za (Except.ok.inj rn).symm).elim
  · rw [zero] at rm
    exact (zb (Except.ok.inj rm).symm).elim
  · have := before_sound order ra rn rb
    omega
  · have := before_sound order rb rm ra
    omega

end Vive.Core.ByteRanges.Window
