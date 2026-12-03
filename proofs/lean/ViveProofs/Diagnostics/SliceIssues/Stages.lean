-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SliceIssues.Requests
import ViveProofs.Diagnostics.Ordered

/-! Identify the first declaration or operation in the actual failing phase of exclusive-slice lowering. -/
namespace ViveProofs.Diagnostics.SliceIssues
open Vive.Core

open ExclusiveSlices

def forPair (scope : ProcedureScope) (d : Proc) := pairRequest scope d (children d)

abbrev Pair (p : Program) (scope : ProcedureScope) := Issue (forPair scope) p.procs {}
abbrev Edit (p : Program) (scope : ProcedureScope) (n : Names) (stem : String) :=
  Issue (editRequest p.records scope n stem) p.procs ({},[])

theorem Pair.causeOf (h : Pair p scope msg) : PairIssue scope h.proc h.line h.cause := pair_cause h.rejected

theorem Edit.causeOf (h : Edit p scope n stem msg) : EditIssue p.records scope h.proc h.state h.line h.cause :=
  edit_cause h.rejected

def target (scope : ProcedureScope) (b : MethodBinding) := Check.atSource b.location (boundTargets scope b)

abbrev Bound (p : Program) (scope : ProcedureScope) := FirstError (target scope) p.bindings

theorem Bound.causeOf (h : Bound p scope i msg) : ∃ b why, p.bindings[i]? = some b ∧
    BindingIssue scope b why ∧ msg = report b.location why := by
  obtain ⟨b,hit,bad⟩ := h.item
  obtain ⟨cause,found,txt⟩ := (atSource_iff _).mp bad
  exact ⟨b,cause,hit,binding_cause found,txt⟩

private theorem flat {f : α → Result (List β)} {ls : List α} (err : ls.flatMapM f = .error msg) :
    ∃ i, FirstError f ls i msg := by
  induction ls with
  | nil => contradiction
  | cons a tail ih =>
    rw [List.flatMapM_cons] at err
    rcases (bind_error _ _).mp err with bad | ⟨out,done,err⟩
    · exact ⟨_,.here bad⟩
    rcases (bind_error _ _).mp err with bad | ⟨_,_,err⟩
    · obtain ⟨_,stop⟩ := ih bad
      exact ⟨_,.next done stop⟩
    · contradiction

abbrev Rewrite (p : Program) (scope : ProcedureScope) ids edits n pairs bound :=
  FirstError (lowerProc p.records scope ids edits n pairs bound) p.procs

/-- Failed adapter discovery retains the completed earlier scans.
    Rewriting starts once pair, resident and binding discovery finish. -/
inductive Rejected (p : Program) (scope : ProcedureScope) (msg : String) : Prop
  | pair (stop : Pair p scope msg)
  | edit (pairs : pairTargets scope p.procs = .ok pairs_) (stop : Edit p scope n stem msg)
  | binding (pairs : pairTargets scope p.procs = .ok pairs_)
      (edits : editTargets p.records scope n stem p.procs = .ok (ids,workers)) (stop : Bound p scope i msg)
  | rewrite (pairs : pairTargets scope p.procs = .ok pairs_)
      (edits : editTargets p.records scope n stem p.procs = .ok (targets,workers))
      (bindings : p.bindings.flatMapM (target scope) = .ok bs)
      (stop : Rewrite p scope ids targets n
        {nestedSplits := publicPairs ++ pairs_.nestedSplits,ranges := publicPairs ++ pairs_.ranges} bs i msg)

abbrev signatures (hs : List Proc) (es : List SliceInterface) := hs ++ es.map (·.source)

inductive Lower (p : Program) (hs : List Proc) (es : List SliceInterface) (msg : String) : Prop
  | declarations (err : ProcedureScope.bind p.procs = .error msg)
  | imports (install : ProcedureScope.bind p.procs = .ok locals)
      (err : locals.addImports (signatures hs es) = .error msg)
  | select (install : ProcedureScope.bind p.procs = .ok locals)
      (attach : locals.addImports (signatures hs es) = .ok scope) (issue : Rejected p scope msg)

theorem lower_error (err : ExclusiveSlices.lower p hs es pkg retain = .error msg) : Lower p hs es msg := by
  simp only [ExclusiveSlices.lower,pure_bind] at err
  split at err <;> try contradiction
  rcases (bind_error _ _).mp err with bad | ⟨locals,install,err⟩
  · exact .declarations bad
  rcases (bind_error _ _).mp err with bad | ⟨scope,attach,err⟩
  · exact .imports install bad
  rcases (bind_error _ _).mp err with bad | ⟨_,pairs,err⟩
  · obtain ⟨stop⟩ := discover_iff.mp bad
    exact .select install attach (.pair stop)
  rcases (bind_error _ _).mp err with bad | ⟨⟨targets,workers⟩,edits,err⟩
  · obtain ⟨stop⟩ := discover_iff.mp bad
    exact .select install attach (.edit pairs stop)
  rcases (bind_error _ _).mp err with bad | ⟨_,bindings,err⟩
  · obtain ⟨i,stop⟩ := flat bad
    exact .select install attach (.binding pairs edits stop)
  rcases (bind_error _ _).mp err with bad | ⟨_,_,err⟩
  · obtain ⟨i,stop⟩ := (list_error_iff ..).mp bad
    exact .select install attach (.rewrite pairs edits bindings stop)
  · contradiction

end ViveProofs.Diagnostics.SliceIssues
