-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Memory.Runtime
import Vive.Memory.Spans

/-! Individual accesses within a loan, including their effects on a live heap. -/
namespace Vive.Memory

def Event.races (a b : Event) : Prop :=
  a.addr = b.addr ∧ (a.action.mode = .write ∨ b.action.mode = .write)

/-- A footprint on raw addresses. It mentions neither the checker nor an instruction's
source spelling, so it can describe the events of an entire subtree. -/
def Loan.covers (l : Loan) (e : Event) : Prop :=
  ∃ i, i < l.span.len ∧ l.span.addr i = e.addr ∧ l.grants e.action.mode

theorem Loan.reborrow_covers {child parent : Loan} (h : child.reborrow parent)
    {e : Event} (he : child.covers e) : parent.covers e := by
  obtain ⟨i, hi, hiaddr, mode⟩ := he
  obtain ⟨j, hj, same⟩ := Span.addr_within h.1 hi
  refine ⟨j, hj, same.symm.trans hiaddr, ?_⟩
  rcases h.2 with pwrite | cread
  · exact .inl pwrite
  · exact .inr (mode.resolve_left (by simp [cread]))

theorem compatible_noRace {a b : Loan} {e f : Event} (h : a.compatible b)
    (he : a.covers e) (hf : b.covers f) : ¬ e.races f := by
  intro ⟨same, writes⟩
  obtain ⟨i, hi, haddr, mode⟩ := he
  obtain ⟨j, hj, haddr', mode'⟩ := hf
  rcases h with sep | ⟨ha, hb⟩
  · exact Span.disjoint_addr_ne sep hi hj (haddr.trans (same.trans haddr'.symm))
  · have er := mode.resolve_left (by simp [ha])
    have fr := mode'.resolve_left (by simp [hb])
    simp [er, fr] at writes

/-- Swapping independent steps preserves the final heap and both workers' own
observations, including when the workers read the same location. -/
theorem Event.commute {e f : Event} (independent : ¬ e.races f) (mem : Store) :
    let (me, xe) := e.perform mem
    let (mf, xf) := f.perform mem
    let (mef, xf') := f.perform me
    let (mfe, xe') := e.perform mf
    mef = mfe ∧ xe = xe' ∧ xf = xf' := by
  rcases e with ⟨a, x⟩
  rcases f with ⟨b, y⟩
  cases x <;> cases y
  · exact ⟨rfl, rfl, rfl⟩
  · have h : a ≠ b := fun eq => independent ⟨eq, Or.inr rfl⟩
    simp [perform, h]
  · have h : a ≠ b := fun eq => independent ⟨eq, Or.inl rfl⟩
    simp [perform, Ne.symm h]
  · have h : a ≠ b := fun eq => independent ⟨eq, Or.inl rfl⟩
    refine ⟨?_, rfl, rfl⟩
    funext z
    by_cases az : z = a <;> by_cases bz : z = b <;> simp_all [perform]

theorem event_noFault {sizes : Layout} (mem : Store) {l : Loan} {e : Event}
    (hf : l.span.fits sizes) (he : l.covers e) : step? sizes mem e = some (e.perform mem) := by
  obtain ⟨i, hi, haddr, _⟩ := he
  unfold Span.fits at hf
  cases hsize : sizes[l.span.alloc]? with
  | none => simp [hsize] at hf
  | some cap =>
    simp [hsize] at hf
    have hbound : l.span.start + i < cap := by omega
    simp [step?, ← haddr, Span.addr, hsize, hbound]

theorem access_noFault {sizes : Layout} (mem : Store) {l : Loan} {op : Instr}
    (hf : l.span.fits sizes) (hi : l.allows op) :
    ∃ next result, step? sizes mem (op.erase l) = some (next, result) :=
  ⟨_, _, event_noFault mem hf ⟨op.index, hi.1, rfl, hi.2⟩⟩

theorem readAt_matches_step {s : Span} (fits : s.fits sizes) (valid : i < s.len) :
    step? sizes m ((⟨i, .load⟩ : Instr).erase ⟨s, .read⟩) =
      (s.readAt m i).map (m, ·) := by
  have cover : (⟨s, .read⟩ : Loan).covers ((⟨i, .load⟩ : Instr).erase ⟨s, .read⟩) :=
    ⟨i, valid, rfl, Or.inr rfl⟩
  rw [event_noFault m fits cover]
  simp [Span.readAt, valid, Instr.erase, Event.perform]

/-- A client given just a relative read operation can choose its next index
    from earlier results. Equal slices at different backing addresses present
    the same read function, including out-of-range requests. -/
theorem read_query_agrees {s t : Span} {m n : Store} (query : (Nat → Option Nat) → α)
    (lengths : s.len = t.len)
    (same : ∀ i, i < s.len → m (s.addr i) = n (t.addr i)) :
    query (s.readAt m) = query (t.readAt n) := by
  apply congrArg query
  funext i
  by_cases valid : i < s.len <;> simp [Span.readAt, ← lengths, valid, same]

end Vive.Memory
