-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Memory.Events

/-! Checked forks borrow views from their parent until both children join.
    Every interleaving respects the parent’s footprint and has no conflicting accesses. -/
namespace Vive.Memory

namespace Program

/-- Every successful dynamic split can supply sibling loans. No further aliasing
condition on the cut is needed. -/
theorem check_split {root : Loan} {a b : Span} {cut : Nat}
    (hs : root.span.split? cut = some (a, b)) (p q : Program) :
    (.fork ⟨a, root.mode⟩ p ⟨b, root.mode⟩ q : Program).check root =
    (p.check ⟨a, root.mode⟩ && q.check ⟨b, root.mode⟩) := by
  obtain ⟨ha, hb, sep, _⟩ := Span.split?_sound hs
  have grants : root.grants root.mode := by cases h : root.mode <;> simp [Loan.grants, h]
  simp [check, Loan.reborrow, Loan.compatible, ha, hb, sep, grants]

/-- Check actual raw events at every fork, including pairs buried under nested forks.
A sequence orders its two subprograms, so there is no cross-sequence race. -/
def raceFree (p : Program) (l : Loan) : Prop :=
  match p with
  | .skip | .access _ => True
  | .seq p q => p.raceFree l ∧ q.raceFree l
  | .fork a p b q => p.raceFree a ∧ q.raceFree b ∧
    ∀ x ∈ p.events a, ∀ y ∈ q.events b, ¬ x.races y

theorem sound (p : Program) (l : Loan) (accepted : p.check l = true) :
    p.raceFree l ∧ ∀ e ∈ p.events l, l.covers e := by
  induction p generalizing l with
  | skip => simp [events, raceFree]
  | access op =>
    simp [check] at accepted
    exact ⟨True.intro, by
      simpa [events] using (show l.covers (op.erase l) from
        ⟨op.index, accepted.1, rfl, accepted.2⟩)⟩
  | seq p q ih jh =>
    simp [check] at accepted
    obtain ⟨ps, pc⟩ := ih l accepted.1
    obtain ⟨qs, qc⟩ := jh l accepted.2
    refine ⟨⟨ps, qs⟩, ?_⟩
    intro e he
    exact (List.mem_append.mp he).elim (pc _) (qc _)
  | fork a p b q ih jh =>
    simp [check] at accepted
    obtain ⟨⟨⟨ac, bc, sep⟩, hp⟩, hq⟩ := accepted
    obtain ⟨ps, pc⟩ := ih a hp
    obtain ⟨qs, qc⟩ := jh b hq
    refine ⟨⟨ps, qs, fun x hx y hy => compatible_noRace sep (pc x hx) (qc y hy)⟩, ?_⟩
    intro e he
    rcases List.mem_append.mp he with hp | hq
    · exact Loan.reborrow_covers ac (pc e hp)
    · exact Loan.reborrow_covers bc (qc e hq)

end Program

theorem Interleave.mem_source {xs ys zs : List α} (hs : Interleave xs ys zs)
    {x : α} (hx : x ∈ zs) : x ∈ xs ∨ x ∈ ys := by
  induction hs with
  | nil => simp at hx
  | left h ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl (by simp)
    · rcases ih hx with hl | hr
      · exact .inl (List.mem_cons_of_mem _ hl)
      · exact .inr hr
  | right h ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr (by simp)
    · rcases ih hx with hl | hr
      · exact .inl hl
      · exact .inr (List.mem_cons_of_mem _ hr)

theorem Trace.mem_events {p : Program} {l : Loan} {xs : List Event} (tr : Trace p l xs)
    {e : Event} (he : e ∈ xs) : e ∈ p.events l := by
  induction tr with
  | skip => exact he
  | access => exact he
  | seq _ _ ih jh => exact List.mem_append.mpr ((List.mem_append.mp he).imp ih jh)
  | fork _ _ sh ih jh => exact List.mem_append.mpr ((sh.mem_source he).imp ih jh)

theorem Program.noFault (p : Program) (l : Loan) {sizes : Layout}
    (admitted : p.checkRoot sizes l = true) {xs : List Event} (tr : Trace p l xs) (mem : Store) :
    ∃ finalMem, run? sizes mem xs = some finalMem := by
  obtain ⟨live, accepted⟩ : l.span.fits sizes ∧ p.check l = true := by
    simpa [Program.checkRoot] using admitted
  have allCover : ∀ e ∈ xs, l.covers e :=
    fun e he => (p.sound l accepted).2 e (tr.mem_events he)
  clear tr
  induction xs generalizing mem with
  | nil => exact ⟨mem, rfl⟩
  | cons e tail ih =>
    have hs := event_noFault mem live (allCover e (by simp))
    simpa [run?, hs] using ih (e.perform mem).1
      (fun x hx => allCover x (List.mem_cons_of_mem _ hx))

/-- Every event of a checked read-only trace leaves its heap intact. If two
    heaps agree on the granted cells, that step returns the same word on both. -/
theorem Trace.read_observation {sizes : Layout} {s : Span} {p : Program}
    (typed : p.checkRoot sizes ⟨s, .read⟩ = true) (tr : Trace p ⟨s, .read⟩ xs)
    (inTrace : e ∈ xs) (agree : ∀ i, i < s.len → m (s.addr i) = n (s.addr i)) :
    ∃ v, step? sizes m e = some (m, v) ∧ step? sizes n e = some (n, v) := by
  obtain ⟨fits, accepted⟩ : s.fits sizes ∧ p.check ⟨s, .read⟩ = true := by
    simpa [Program.checkRoot] using typed
  have covered := (p.sound ⟨s, .read⟩ accepted).2 e (tr.mem_events inTrace)
  rw [event_noFault m fits covered, event_noFault n fits covered]
  obtain ⟨i, inside, addr, granted⟩ := covered
  rcases e with ⟨a, act⟩
  cases act with
  | store w => simp [Loan.grants, Action.mode] at granted
  | load =>
    refine ⟨m a, rfl, ?_⟩
    change s.addr i = a at addr
    have same : m a = n a := by
      rw [← addr]
      exact agree i inside
    simp [Event.perform, same]

end Vive.Memory
