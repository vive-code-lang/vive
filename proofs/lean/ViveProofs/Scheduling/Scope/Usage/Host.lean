-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Scope.Usage.Positions

namespace ViveProofs.Scheduling.Scope.Usage
open Vive.Surface

open Vive.Surface.Elaboration
open Host (resolveWith)
open scoped ViveProofs.Scheduling.Scope.Usage

def hostStep : Host.Step → Paths
  | .index _ e _ => ofExpr e
  | _ => idle

def hostSteps (p : Host.Path) := sequence (p.steps.toList.map hostStep)

private theorem pushed (path : Host.Path) (s : Host.Step) :
    hostSteps {path with steps := path.steps.push s,type := ty} = followed (hostSteps path) (hostStep s) := by
  simp [hostSteps,sequence_append,sequence]

private theorem indexed (e : Expr) (found : resolveWith.walk field locals e = .ok (some p)) :
    ofExpr e = hostSteps p := by
  cases e <;> simp only [resolveWith.walk,pure,Except.pure] at found <;> try {cases found}
  case name n =>
    split at found <;> try {cases found}
    split at found <;> cases found <;> simp [hostSteps,sequence,ofExpr]
  case field base name =>
    obtain ⟨prev,hit,found⟩ := Vive.Core.Result.bind_ok found
    cases prev with
    | none => cases found
    | some q =>
      have eq := indexed base hit
      dsimp only at found
      split at found
      · split at found <;> try contradiction
        cases found
        simpa [ofExpr,pushed,hostStep] using eq
      · obtain ⟨_,_,found⟩ := Vive.Core.Result.bind_ok found
        cases found
        simpa [ofExpr,pushed,hostStep] using eq
      · contradiction
  case index base site i =>
    obtain ⟨prev,hit,found⟩ := Vive.Core.Result.bind_ok found
    cases prev with
    | none => cases found
    | some q =>
      have eq := indexed base hit
      dsimp only at found
      split at found <;> try contradiction
      cases found
      simp [ofExpr,pushed,hostStep,eq]

@[usage_steps] theorem hostPath_still (e) : Still (hostPath e) keep := by
  unfold hostPath
  preserve

def hostResult (e : Expr) : Option {p : Host.Path // Host.SmallerIndices e p} → Prop
  | none => True
  | some p => ofExpr e = hostSteps p.val

theorem Yields.failed : Yields valid (atSite s code message) := ⟨fun h => (atSite_failed h).elim⟩

/-- Host path resolution retains each source index exactly once,
    in the order of projection from the root. -/
theorem host_reads : Yields (hostResult e) (hostPath e) := by
  unfold hostPath
  repeat' first
    | (intro)
    | with_reducible apply Yields.bind
    | with_reducible exact Yields.failed
    | with_reducible apply Yields.pure
    | exact True.intro
    | (exact indexed _ (by assumption))
    | simp only
    | split

end ViveProofs.Scheduling.Scope.Usage
