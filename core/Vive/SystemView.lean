import Vive.SystemBank
import Vive.System.ViewRuntime
import Vive.Memory.Trace

/-! Scoped forks over a single owned row. Allocation zero in a view program is
    relative to that row, so each root uses the actual extent of the selected
    buffer. The choice of which sibling steps first is local to the evaluator.
    The race and fault guarantees apply to every legal interleaving. -/

namespace Vive.System

open Vive.Memory

private theorem weave_nil_left (choice : Bool) (ys : List α) : weave choice [] ys = ys := by
  cases ys <;> rfl

private theorem weave_nil_right (choice : Bool) (xs : List α) : weave choice xs [] = xs := by
  cases xs <;> rfl

private theorem weave_valid (choice : Bool) (xs ys : List α) :
    Interleave xs ys (weave choice xs ys) := by
  induction xs generalizing ys with
  | nil =>
    induction ys with
    | nil => exact .nil
    | cons y ys ih => exact .right (by simpa only [weave_nil_left] using ih)
  | cons x xs ih =>
    cases ys with
    | nil => exact .left (by simpa only [weave_nil_right] using ih [])
    | cons y ys =>
      cases choice
      · exact .left (.right (ih ys))
      · exact .right (.left (ih ys))

theorem viewTrace_valid (p : Program) (l : Loan) (choice : Bool) :
    Trace p l (viewTrace p l choice) := by
  induction p generalizing l with
  | skip => exact .skip
  | access op => exact .access
  | seq p q hp hq => exact .seq (hp l) (hq l)
  | fork a p b q hp hq => exact .fork (hp a) (hq b) (weave_valid choice _ _)

private theorem runView_inv {p : Program} {r out : Row} {choice : Bool}
    (h : runView? p r choice = some out) :
    ∃ (old : Array Word) (e : Nat) (mem : Store), r.val = .owner e old ∧
      p.checkRoot #[old.size] (rootView old.size) = true ∧
      Memory.run? #[old.size] (readCells old) (viewTrace p (rootView old.size) choice) = some mem ∧
      out = {r with val := .owner e (materialize old.size mem)} := by
  cases hv : r.val with
  | vacant | word | variant => simp [runView?, hv] at h
  | owner e old =>
    refine ⟨old, e, ?_⟩
    by_cases hc : p.checkRoot #[old.size] (rootView old.size) = true
    · cases hm : Memory.run? #[old.size] (readCells old) (viewTrace p (rootView old.size) choice) with
      | none => simp [runView?, hv, hc, hm] at h
      | some mem =>
        refine ⟨mem, rfl, hc, rfl, ?_⟩
        simpa [runView?, hv, hc, hm] using h.symm
    · simp [runView?, hv, hc] at h

theorem runView_accounted (hr : Accounted r) (h : runView? p r choice = some out) :
    Accounted out := by
  obtain ⟨_, _, _, hv, _, _, rfl⟩ := runView_inv h
  exact replaceCells_accounted hr hv _

theorem runView_bank (h : runView? p r choice = some out) : out.bank = r.bank := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := runView_inv h
  rfl

theorem runView_owner (h : runView? p r choice = some out) :
    ∃ old e new, r.val = .owner e old ∧ out.val = .owner e new ∧ new.size = old.size := by
  obtain ⟨old, e, mem, hv, _, _, rfl⟩ := runView_inv h
  exact ⟨old, e, _, hv, rfl, by simp [materialize]⟩

theorem runView_sound (h : runView? p r choice = some out) :
    ∃ e old, r.val = .owner e old ∧
      p.checkRoot #[old.size] (rootView old.size) = true ∧
      p.raceFree (rootView old.size) ∧
      ∀ xs, Trace p (rootView old.size) xs → ∀ mem,
        ∃ finalMem, Memory.run? #[old.size] mem xs = some finalMem := by
  obtain ⟨old, e, _, hv, hc, _, _⟩ := runView_inv h
  have inner : (rootView old.size).span.fits #[old.size] ∧ p.check (rootView old.size) = true := by
    simpa [Program.checkRoot] using hc
  exact ⟨e, old, hv, hc, (p.sound _ inner.2).1, fun _ tr mem => p.noFault _ hc tr mem⟩

namespace ViewExamples

private def view (start len : Nat) : Loan := ⟨⟨0, start, len⟩, .write⟩
private def put (index value : Nat) : Program := .access ⟨index, .store value⟩
private def buf : Row := ⟨37, 1, .owner 0 #[3, 4, 5, 6], [], []⟩
private def workers (start len : Nat) : Program :=
  .fork (view 0 2) (.seq (put 1 11) (put 0 (2^64 + 7)))
    (view start len) (.seq (put 0 22) (.access ⟨1, .load⟩))

example : runView? (workers 2 2) buf false =
    some {buf with val := .owner 0 #[7, 11, 22, 6]} := by decide
example : runView? (workers 2 2) buf true = runView? (workers 2 2) buf false := by decide
example : runView? (workers 1 2) buf true = none := by decide
example : runView? (workers 3 2) buf true = none := by decide

end ViewExamples
end Vive.System
