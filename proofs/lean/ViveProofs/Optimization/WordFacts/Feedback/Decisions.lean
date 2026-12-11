-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.StoredWordBounds
import ViveProofs.Optimization.WordFacts.Feedback.Workers
import ViveProofs.Optimization.WordFacts.Physical.Invocation

namespace ViveProofs.Optimization.WordFacts.Feedback
open Vive.Core SSA SSA.WordFacts

open Reference Physical
variable {w : Optimizer.Procedure} {g : Checked} {args : Loops.Inputs}

def MatchesOrTest (w : Optimizer.Procedure) (pc : Nat) (actual chosen : Bool) :=
  actual = chosen ∨ pc ∈ w.loops.wordTests ∧ chosen = true

private theorem tagged {c : Context} (state : AtFrame c pc s) (h : Tagged c pc take)
    (site : c.p.code[pc]? = some (.step (.cmp cmp a b) i j))
    (left : readArg s a = .ok x) (right : readArg s b = .ok y) : cmp.eval x y = take := by
  let m : Memory := {}
  have raw : runOp {} s m (.cmp cmp a b) = .ok ⟨cmp.eval x y,s,m⟩ := by
    simp [runOp,left,right,bind,Except.bind,pure,Except.pure]
  exact state.selected h site raw

/-- A word decision originating from the scalar analysis predicts the
actual edge. An ordered loop can supply its own arithmetic proof. -/
theorem Uses.decision (uses : Uses g args w) (state : AtFrame (usingFormals args.arguments w.proc) pc s)
    (raw : Vive.Analysis.Visit (RawStep w.proc policy) initial pc s)
    (site : w.proc.code[pc]? = some (.step (.cmp cmp a b) i j))
    (chosen : w.wordDecision? pc cmp a b = some take)
    (left : readArg s a = .ok x) (right : readArg s b = .ok y) : MatchesOrTest w pc (cmp.eval x y) take := by
  unfold Optimizer.Procedure.wordDecision? at chosen
  by_cases same : a = b
  · subst b
    cases Except.ok.inj (left.symm.trans right)
    left
    cases cmp <;> simpa [IR.Cmp.eval] using chosen
  simp only [beq_iff_eq,same,↓reduceIte] at chosen
  cases pick : w.wordDecisions[pc]? with
  | some dir =>
    have eq : dir = take := by simpa [pick] using chosen
    rw [eq] at pick
    rcases uses.2.2 _ _ pick with source | loop
    · exact .inl (tagged state source site left right)
    · exact .inr loop
  | none =>
    rw [pick] at chosen
    split at chosen
    · exact .inl (w.storedWords.comparison_on_visit raw chosen left right)
    · contradiction

theorem Uses.reachable (uses : Uses g args w) (cert : Physical.Program g root args.arguments mode peers)
    (entry : g.findProc? root = some q) (reach : Reachable g policy q initial mem w.proc pc s)
    (site : w.proc.code[pc]? = some (.step (.cmp cmp a b) i j))
    (chosen : w.wordDecision? pc cmp a b = some take)
    (left : readArg s a = .ok x) (right : readArg s b = .ok y) : MatchesOrTest w pc (cmp.eval x y) take :=
  let ⟨_,trace⟩ := reach.history
  uses.decision (cert.reachable entry reach) trace.toRaw site chosen left right

end ViveProofs.Optimization.WordFacts.Feedback
