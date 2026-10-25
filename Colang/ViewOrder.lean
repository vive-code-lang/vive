import Colang.SystemView

/-! Serializing a scoped view fork preserves its final store. This fragment has
literal stores and loads whose returned words do not affect control. The theorem
makes no claim that different legal interleavings have the same event order. -/
namespace Colang.Memory

/-- Apply an erased event list on addresses known to be live. -/
def applyTrace : List Event → Store → Store
  | [], mem => mem
  | e :: xs, mem => applyTrace xs (e.perform mem).1

private theorem apply_append (xs ys : List Event) (mem : Store) :
    applyTrace (xs ++ ys) mem = applyTrace ys (applyTrace xs mem) := by
  induction xs generalizing mem with
  | nil => rfl
  | cons e xs ih => exact ih (e.perform mem).1

private theorem commute_one (xs : List Event) (f : Event) (mem : Store)
    (sep : ∀ e ∈ xs, ¬ e.races f) :
    applyTrace xs (f.perform mem).1 = (f.perform (applyTrace xs mem)).1 := by
  induction xs generalizing mem with
  | nil => rfl
  | cons e xs ih =>
    have commute : (f.perform (e.perform mem).1).1 = (e.perform (f.perform mem).1).1 :=
      (Event.commute (sep e (by simp)) mem).1
    simp only [applyTrace]
    rw [← commute]
    exact ih _ (fun x hx => sep x (List.mem_cons_of_mem _ hx))

private theorem Interleave.serial {xs ys zs : List Event} (sh : Interleave xs ys zs)
    (sep : ∀ x ∈ xs, ∀ y ∈ ys, ¬ x.races y) (mem : Store) :
    applyTrace zs mem = applyTrace ys (applyTrace xs mem) := by
  induction sh generalizing mem with
  | nil => rfl
  | left _ ih =>
    exact ih (fun x hx => sep x (List.mem_cons_of_mem _ hx)) _
  | @right xs ys zs y _ ih =>
    rw [applyTrace, ih (fun x hx b hb => sep x hx b (List.mem_cons_of_mem _ hb)),
      commute_one xs y _ (fun x hx => sep x hx y (by simp))]
    rfl

private theorem Trace.apply_eq_sourceOrder {p : Program} {l : Loan} {xs : List Event}
    (tr : Trace p l xs) (safe : p.raceFree l) (mem : Store) :
    applyTrace xs mem = applyTrace (p.events l) mem := by
  induction tr generalizing mem with
  | skip => rfl
  | access => rfl
  | seq _ _ ih jh =>
    simp only [Program.events, apply_append]
    rw [ih safe.1, jh safe.2]
  | fork left right sh ih jh =>
    have sep := safe.2.2
    rw [sh.serial (fun e he f hf => sep e (left.mem_events he) f (right.mem_events hf)) mem,
      ih safe.1, jh safe.2.1]
    exact (apply_append _ _ _).symm

private theorem run_eq_apply (xs : List Event) (mem : Store) {sizes : Layout} {l : Loan}
    (live : l.span.fits sizes) (covers : ∀ e ∈ xs, l.covers e) :
    run? sizes mem xs = some (applyTrace xs mem) := by
  induction xs generalizing mem with
  | nil => rfl
  | cons e xs ih =>
    simpa [run?, applyTrace, event_noFault mem live (covers e (by simp))]
      using ih (e.perform mem).1 (fun f hf => covers f (List.mem_cons_of_mem _ hf))

/-- Every legal interleaving has precisely the serial, left-to-right heap result. -/
theorem Trace.run_eq_sourceOrder {p : Program} {l : Loan} {xs : List Event} (tr : Trace p l xs)
    {sizes : Layout} (ok : p.checkRoot sizes l = true) (mem : Store) :
    run? sizes mem xs = some (applyTrace (p.events l) mem) := by
  obtain ⟨live, chk⟩ : l.span.fits sizes ∧ p.check l = true := by
    simpa [Program.checkRoot] using ok
  obtain ⟨safe, covers⟩ := p.sound l chk
  rw [run_eq_apply xs mem live (fun e he => covers e (tr.mem_events he)),
    tr.apply_eq_sourceOrder safe mem]

theorem Trace.run_deterministic {p : Program} {l : Loan} {xs ys : List Event}
    (left : Trace p l xs) (right : Trace p l ys) {sizes : Layout}
    (ok : p.checkRoot sizes l = true) (mem : Store) :
    run? sizes mem xs = run? sizes mem ys :=
  (left.run_eq_sourceOrder ok mem).trans (right.run_eq_sourceOrder ok mem).symm

end Colang.Memory

namespace Colang.System

/-- The hosted UInt64 array, including truncation when materializing word stores,
is independent of which worker runs first. -/
theorem runView_choice (p : Memory.Program) (r : Row) (a b : Bool) :
    runView? p r a = runView? p r b := by
  unfold runView?
  cases val : r.val <;> simp only
  rename_i e cells
  split
  · rename_i chk
    rw [(viewTrace_valid p (rootView cells.size) a).run_deterministic
      (viewTrace_valid p (rootView cells.size) b) chk]
  · rfl

end Colang.System
