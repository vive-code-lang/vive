-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Elaboration

/-! VC-018. The state for a rejected instruction is precisely the
    result of checking every preceding instruction in source order.
    This applies to elaboration (which builds new slots while it
    scans) as well as to the later resolution of instruction PCs. -/
namespace ViveProofs.Diagnostics.Instructions
open Vive.Core Check.Elaboration

variable {σ α : Type}

def atPC (read : σ → Nat → Line → Result σ) (lines : Array Line) (s : σ) (pc : Nat) :=
  read s pc lines[pc]!

/-- The contents of the compiler's builder at the start of PC `i`. -/
def prior (read : σ → Nat → Line → Result σ) (lines : Array Line) (initial : σ) (i : Nat) :=
  (List.range i).foldlM (atPC read lines) initial

private def visit (f : σ → α → Result σ) (a : α) (s : σ) : Result (ForInStep σ) := do
  return .yield (← f s a)

private theorem visit_eq (f : σ → α → Result σ) (xs : List α) (initial : σ) :
    forIn xs initial (visit f) = xs.foldlM f initial := by
  induction xs generalizing initial with
  | nil => rfl
  | cons a xs ih =>
    rw [List.forIn_cons,List.foldlM_cons]
    unfold visit
    cases f initial a <;> simp [bind,Except.bind,pure,Except.pure]
    apply ih

theorem fold_eq (read : σ → Nat → Line → Result σ) (lines : Array Line) (initial : σ) :
    foldLines lines initial read = prior read lines initial lines.size := by
  rw [prior,←visit_eq]
  simp only [foldLines,bind_pure,pure_bind,Std.Range.forIn'_eq_forIn'_range']
  unfold forIn
  apply List.forIn'_congr (by simp [List.range_eq_range']) rfl
  intro i h state
  rw [visit,atPC,getElem!_pos lines i (List.mem_range.mp h)]

theorem prior_next (read : σ → Nat → Line → Result σ) (lines : Array Line) (start : σ) (i : Nat) :
    prior read lines start (i+1) = (prior read lines start i).bind (fun s => atPC read lines s i) := by
  simp only [prior,List.range_succ,List.foldlM_append,List.foldlM_cons,List.foldlM_nil,bind_pure]
  rfl

variable {read : σ → Nat → Line → Result σ}

private theorem propagated (bad : prior read lines start i = .error msg) (le : i ≤ n) :
    prior read lines start n = .error msg := by
  induction n with
  | zero => simpa [Nat.eq_zero_of_le_zero le] using bad
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · rwa [←eq]
    · rw [prior_next,ih (by omega)]; rfl

/-- The point of failure carries the actual instruction, the complete
    builder state immediately before it, and its unaltered diagnostic. -/
structure Rejection (read : σ → Nat → Line → Result σ) (lines : Array Line) (start : σ)
    (pc : Nat) (line : Line) (state : σ) (msg : String) : Prop where
  found : lines[pc]? = some line
  prefix_ : prior read lines start pc = .ok state
  failure : read state pc line = .error msg

theorem Rejection.before (h : Rejection read lines start pc line state msg) (le : i ≤ pc) :
    ∃ s, prior read lines start i = .ok s := by
  cases got : prior read lines start i with
  | ok s => exact ⟨s,rfl⟩
  | error e => have bad := propagated got le; rw [h.prefix_] at bad; contradiction

theorem Rejection.after (h : Rejection read lines start pc line state msg) (lt : pc < i) :
    prior read lines start i = .error msg := by
  apply propagated (i := pc+1) (le := lt)
  obtain ⟨inside,rfl⟩ := Array.getElem?_eq_some_iff.mp h.found
  rw [prior_next,h.prefix_]
  simpa [atPC,Except.bind,getElem!_pos lines pc inside] using h.failure

theorem Rejection.unique (x : Rejection read lines start i a s m) (y : Rejection read lines start j b t n) :
    i = j ∧ a = b ∧ s = t ∧ m = n := by
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have bad := x.after lt; rw [y.prefix_] at bad; contradiction
  · subst j
    cases Option.some.inj (x.found.symm.trans y.found)
    cases Except.ok.inj (x.prefix_.symm.trans y.prefix_)
    exact ⟨rfl,rfl,rfl,Except.error.inj (x.failure.symm.trans y.failure)⟩
  · have bad := y.after gt; rw [x.prefix_] at bad; contradiction

private theorem rejected (bad : prior read lines start i = .error msg) (fits : i ≤ lines.size) :
    ∃ pc line state, Rejection read lines start pc line state msg := by
  induction i with
  | zero => cases bad
  | succ n ih =>
    rw [prior_next] at bad
    cases step : prior read lines start n with
    | error e =>
      simp [step,Except.bind] at bad
      subst e
      exact ih step (by omega)
    | ok s =>
      have inside : n < lines.size := by omega
      exact ⟨n,lines[n],s,getElem?_pos lines n inside,step,by simpa [step,Except.bind,atPC,getElem!_pos lines n inside] using bad⟩

theorem fold_error_iff (read : σ → Nat → Line → Result σ) (lines : Array Line) (start : σ) :
    foldLines lines start read = .error msg ↔ ∃ pc line state, Rejection read lines start pc line state msg := by
  rw [fold_eq]
  constructor
  · exact fun h => rejected h (Nat.le_refl _)
  · rintro ⟨_,_,_,failed⟩
    exact failed.after (Array.getElem?_eq_some_iff.mp failed.found).1

end ViveProofs.Diagnostics.Instructions
