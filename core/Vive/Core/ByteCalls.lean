import Vive.Core.Check.CallTyping.Arguments
import Vive.Core.ByteRanges.View
import Vive.Core.Parallel.Site
import Vive.Memory.Spans

/-! A synchronous call borrows compatible physical ranges from its caller. -/
namespace Vive.Core.ByteRanges

open Vive.Memory
open scoped List

def access (t : Ty) : Mode := if t.isExclusiveView then .write else .read

/-- A whole formal borrows the entire actual with its own access. -/
def callLoan (frame : Nat → View) (a : Nat × Ty) : Loan :=
  { (frame a.1).loan with mode := access a.2 }

/-- The native downgrade flag is independent of the descriptor's spelling. -/
theorem read_descriptor (ok : Ty.acceptsCallArg formal actual) :
    actual.reborrowsAs formal = (actual.isExclusiveView && !formal.isExclusiveView) := by
  rcases (Ty.acceptsCallArg_iff _ _).mp ok with rfl | loan
  · simp [Ty.reborrowsAs]
  simp [Ty.reborrowsAs,(Bool.and_eq_true_iff.mp loan).1]

theorem octet_access (h : Ty.isOctetView t) : t.isView ∧ t.isScalar = false := by
  unfold Ty.isOctetView at h
  split at h <;> first | contradiction | exact ⟨rfl,rfl⟩

private theorem actual_octets (ok : Ty.acceptsCallArg formal actual) (h : formal.isOctetView) :
    actual.isOctetView := by
  rcases (Ty.acceptsCallArg_iff _ _).mp ok with rfl | loan
  · exact h
  have same := (Bool.and_eq_true_iff.mp loan).1
  unfold Ty.sameViewLayout at same
  split at same
  · cases eq_of_beq same
    rename_i m t n
    cases t <;> first | contradiction | rfl
  · contradiction
  · exact (Bool.and_eq_true_iff.mp same).1

structure CallerLoans (d : Proc) (frame : Nat → View) : Prop where
  writer : ∀ i, d.slots[i]!.ty.isOctetView → d.slots[i]!.ty.isExclusiveView → (frame i).mode = .write
  apart : ∀ i j, i ≠ j → d.slots[i]!.ty.isOctetView → d.slots[j]!.ty.isOctetView →
    (frame i).loan.compatible (frame j).loan

private theorem inherits (loans : CallerLoans d frame) (ok : checkCallArg (.ofProc d) ids a.1 a.2 = .ok ())
    (h : a.2.isOctetView) : (callLoan frame a).reborrow (frame a.1).loan := by
  refine ⟨by simp [callLoan,View.loan,Span.within],?_⟩
  have t := (checkCallArg_admitted ok).2
  by_cases write : a.2.isExclusiveView
  · exact .inl (loans.writer _ (actual_octets t h) (Ty.window_writer t write))
  · exact .inr (by simp [callLoan,access,write])

private theorem distinct (loans : CallerLoans d frame) (ne : a.1 ≠ b.1)
    (x : checkCallArg (.ofProc d) left a.1 a.2 = .ok ()) (y : checkCallArg (.ofProc d) right b.1 b.2 = .ok ())
    (fa : a.2.isOctetView) (fb : b.2.isOctetView) : (callLoan frame a).compatible (callLoan frame b) :=
  Loan.compatible_reborrow (loans.apart _ _ ne
    (actual_octets (checkCallArg_admitted x).2 fa) (actual_octets (checkCallArg_admitted y).2 fb))
    (inherits loans x fa) (inherits loans y fb)

private theorem repeated (ok : checkCallArg (.ofProc d) ids i t = .ok ())
    (h : t.isOctetView) (twice : ids.count i > 1) : access t = .read := by
  obtain ⟨view,scalar⟩ := octet_access h
  have use := (checkCallArg_admitted ok).1
  simp [Ty.requiresUniqueActual,Ty.isSharedView,view,scalar,twice] at use
  simp [access,use]

/-- Every raw or typed octet formal inherits a compatible loan, including
    repeated readers among arbitrary other arguments. -/
theorem checked_call_loans (loans : CallerLoans d frame) (slots : args.map Prod.fst = indices)
    (checked : checkCallArgs (.ofProc d) indices args = .ok ()) :
    (∀ a ∈ args, a.2.isOctetView → (callLoan frame a).reborrow (frame a.1).loan) ∧
    args.Pairwise fun a b => a.2.isOctetView → b.2.isOctetView →
      (callLoan frame a).compatible (callLoan frame b) := by
  refine ⟨fun a member => inherits loans (checkCallArgs_member checked a member),
    List.pairwise_iff_forall_sublist.mpr ?_⟩
  intro a b pair fa fb
  have x := checkCallArgs_member checked a (pair.subset (by simp))
  have y := checkCallArgs_member checked b (pair.subset (by simp))
  by_cases same : a.1 = b.1
  · have count := (pair.map Prod.fst).count_le a.1
    have twice : indices.count a.1 > 1 := by simp [← same,slots] at count; omega
    exact Or.inr ⟨repeated x fa twice, repeated y fb (same ▸ twice)⟩
  · exact distinct loans same x y fa fb

/-- Separate worker inputs retain compatible loans across the join. -/
theorem checked_join_loans (s : Parallel.Site) (loans : CallerLoans d frame)
    {left right : List (Nat × Ty)} (ls : left.map Prod.fst = s.left.slots) (rs : right.map Prod.fst = s.right.slots)
    (lc : checkCallArgs (.ofProc d) s.left.slots left = .ok ()) (rc : checkCallArgs (.ofProc d) s.right.slots right = .ok ())
    (la : a ∈ left) (rb : b ∈ right) (fa : a.2.isOctetView) (fb : b.2.isOctetView) :
    (callLoan frame a).compatible (callLoan frame b) := by
  have ne := (List.pairwise_append.mp s.separate).2.2 a.1
    (ls ▸ List.mem_map_of_mem (f := Prod.fst) la) b.1 (rs ▸ List.mem_map_of_mem (f := Prod.fst) rb)
  exact distinct loans ne (checkCallArgs_member lc a la) (checkCallArgs_member rc b rb) fa fb

/-- Admitted whole arguments, including reborrowed windows, have compatible loans.
    Every in-bounds pair of subranges selected for a transfer is therefore disjoint. -/
theorem separateArgs_subspans (d : Proc) (frame : Nat → View) {s t : Span}
    (typed : ∀ i a, d.args[i]? = some a → a.ty.byteCarrier = .mutbytes → (frame i).mode = .write)
    (loans : ∀ i j a b, i ≠ j → d.args[i]? = some a → d.args[j]? = some b →
      a.ty.isByteView = true → b.ty.isByteView = true → (frame i).loan.compatible (frame j).loan)
    (apart : separateArgs d src dst = true)
    (hs : s.within (frame src).loan.span) (ht : t.within (frame dst).loan.span) : s.disjoint t := by
  cases ha : d.args[src]? with
  | none => simp [separateArgs, ha] at apart
  | some a =>
    cases hb : d.args[dst]? with
    | none => simp [separateArgs, ha, hb] at apart
    | some b =>
      simp [separateArgs, ha, hb] at apart
      obtain ⟨⟨ne, read⟩, write⟩ := apart
      have view : b.ty.isByteView = true := by rw [←Ty.carrier_isByteView,write]; rfl
      have exclusive := typed dst b hb write
      have pair := loans src dst a b ne ha hb read view
      exact Span.disjoint_subspans (pair.resolve_right (by simp [View.loan, exclusive])) hs ht

end Vive.Core.ByteRanges
