-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Segment
import Vive.Core.Reference.Library.Span
import Vive.Core.Reference.Provider.Caller
import ViveProofs.Libraries.StructuralKeys.Capture
import ViveProofs.Surface

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

open Machine
open Vive.Compiler.Correspondence Alignment
open Vive.Compiler.Optimization (Segment)

namespace Sites

/-- The complete provider execution is determined by its continuation
    once an ordinary finite segment has finished. -/
theorem continues (s : Segment p pol f stack mem g tail after) :
    Provider.Execution p pol oracle f stack mem host stopped final state ↔
      Provider.Execution p pol oracle g tail after host stopped final state := by
  induction s with
  | nil => rfl
  | cons step _ ih => exact (Provider.Execution.after step).trans ih

private theorem ofSpan (path : Span p pol n (.next f stack m) (.next g tail after)) :
    Segment p pol f stack m g tail after := by
  induction n generalizing f stack m with
  | zero => cases path; exact .nil
  | succ n ih =>
    obtain ⟨_,_,_,step,rest⟩ := path.uncons
    exact .cons step (ih rest)

/-- All intermediate calls of a key worker stay inside the segment.
    There is no external action between the call and its selected exit. -/
theorem invoke (site : q.code[pc]? = some (.step (.call name [] args []) yes no))
    (hit : p.findProc? name = some callee) (local_ : callee.decl.nativeLeaf = none)
    (worker : Returns p pol n (frame callee (gatherArgs s args)) m ok fields m) (covers : args.length ≤ fields.size)
    (stack : List Continuation) :
    Segment p pol ⟨q,pc,s⟩ stack m ⟨q,if ok then yes else no,restoreArgs (moveArgs s args) args fields⟩ stack m := by
  have found : findProc p name = .ok callee := by rw [findProc,hit]
  obtain ⟨_,_,path⟩ := Span.call (f := ⟨q,pc,s⟩) (ks := stack) site (prepare_empty ..)
    found (by simp [local_]) worker (fun _ pref => pref.restore covers)
  exact ofSpan path

def initial (f : Frame) : List Continuation → CheckedProc
  | [] => f.proc
  | k::ks => initial k.caller ks

theorem initial_slots (f : Frame) (pc : Nat) (s : Slots) (ks : List Continuation) :
    initial {f with pc,slots:=s} ks = initial f ks := by
  cases ks <;> rfl

private theorem first (ran : advance p pol f ks m = .ok (.next g ls t)) :
    initial g ls = initial f ks := by
  unfold advance at ran
  split at ran
  · split at ran
    · cases ran
    · split at ran <;> cases ran
      simp only [initial]
      apply initial_slots
    · cases ran
      apply initial_slots
    · obtain ⟨inputs,_,ran⟩ := Result.bind_ok ran
      split at ran
      · obtain ⟨callee,_,ran⟩ := Result.bind_ok ran
        split at ran <;> try contradiction
        cases ran
        apply initial_slots
      · cases ran
        apply initial_slots
    · obtain ⟨_,_,ran⟩ := Result.bind_ok ran
      cases ran
      apply initial_slots
  · contradiction

theorem base (steps : Segment p pol f ks m g ls t) : initial g ls = initial f ks := by
  induction steps with
  | nil => rfl
  | cons step _ ih => exact ih.trans (first step)

theorem append_stack (steps : Segment p pol f ks m g ls t) (extra : List Continuation) :
    Segment p pol f (ks ++ extra) m g (ls ++ extra) t := by
  cases extra with
  | nil => simpa using steps
  | cons x xs =>
    induction steps with
    | nil => exact .nil
    | cons step _ ih => exact .cons (by rw [Machine.advance_stack,step]; rfl) ih

private theorem ordinary (step : Provider.Step p pol Provider.closed f ks m () next ()) :
    advance p pol f ks m = .ok next := by
  cases step with
  | ordinary ran => exact ran
  | foreign call => cases call; contradiction

private theorem path (s : Segment p pol f ks m g ls t) :
    ∃ trace, Surface.Path p pol Provider.closed (.next f ks m) () trace (.next g ls t) () := by
  induction s with
  | nil => exact ⟨_,.nil⟩
  | cons step _ ih =>
    obtain ⟨_,walk⟩ := ih
    exact ⟨_,.step (.ordinary step) walk⟩

private theorem segment {a b : Unit} (h : Surface.Path p pol Provider.closed start a trace stop b)
    (begin_ : start = .next f ks m) (end_ : stop = .next g ls t) : Segment p pol f ks m g ls t := by
  induction h generalizing f ks m with
  | nil => cases begin_; cases end_; exact .nil
  | @step f ks m _ next _ _ _ _ step rest ih =>
    cases begin_
    cases next with
    | stop => cases rest; contradiction
    | next g ls t => exact .cons (ordinary step) (ih rfl end_)

/-- An entire source segment in one activation has an actual selected
    segment with the same slot file and memory and an aligned resume PC.
    Nested call frames are released before either continuation resumes. -/
theorem aligned (c : Alignment.Certificate p q root) (site : Site p q c.names a b pc j)
    (steps : Segment p pol ⟨a,pc,s⟩ [] m ⟨a,dst,t⟩ [] after) :
    ∃ stop, Site p q c.names a b dst stop ∧ ∀ tail, Segment q pol ⟨b,j,s⟩ tail m ⟨b,stop,t⟩ tail after := by
  obtain ⟨_,walk⟩ := path steps
  obtain ⟨next,trace,relation⟩ := walk.transfers c.lookup (.next site .nil)
  cases relation with
  | @next _ worker _ stop _ _ _ _ last saved =>
    cases saved
    have ran := segment trace rfl rfl
    have same : worker = b := base ran
    subst worker
    exact ⟨stop,last,append_stack ran⟩

end Sites

end ViveProofs.Libraries.StructuralKeys
