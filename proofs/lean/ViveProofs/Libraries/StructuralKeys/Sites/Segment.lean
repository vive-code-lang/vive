-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Optimization.Segment
import Vive.Core.Reference.Provider.Caller
import ViveProofs.Libraries.StructuralKeys.Capture
import ViveProofs.Surface

namespace ViveProofs.Libraries.StructuralKeys

open Vive.Core Reference Library IndexedSort

open Machine ParallelReturn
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

theorem under (run_ : exec p pol fuel f stack m = .ok (.returned ok slots,after))
    (saved : Continuation) (tail : List Continuation) :
    Segment p pol f (stack ++ saved :: tail) m (resumeCaller saved ok slots) tail after := by
  induction fuel generalizing f stack m with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨next,step,rest⟩ := Result.bind_ok run_
    have wrapped : advance p pol f (stack ++ saved :: tail) m = .ok (withCaller saved tail next) := by
      rw [advance_with_caller,step]
      rfl
    cases next with
    | next g ks t => exact .cons wrapped (ih rest)
    | stop stop t =>
      cases rest
      exact .cons wrapped .nil

abbrev gather := SlotTransfer.actuals

/-- All intermediate calls of a key worker stay inside the segment.
    There is no external action between the call and its selected exit. -/
theorem invoke (site : q.code[pc]? = some (.step (.call name [] args []) yes no))
    (hit : p.findProc? name = some callee) (local_ : callee.decl.nativeLeaf = none)
    (worker : Returns p pol n (frame callee (gather s args)) m ok fields m) (covers : args.length ≤ fields.size)
    (stack : List Continuation) :
    Segment p pol ⟨q,pc,s⟩ stack m ⟨q,if ok then yes else no,restoreArgs (moveArgs s args) args fields⟩ stack m := by
  let saved : Continuation := ⟨⟨q,pc,moveArgs s args⟩,args,[],yes,no⟩
  have first : advance p pol ⟨q,pc,s⟩ stack m = .ok (.next (frame callee (gather s args)) (saved :: stack) m) := by
    have found : findProc p name = .ok callee := by rw [findProc,hit]
    have ready : prepareCall s args [] = .ok (some (gather s args,[])) := rfl
    simp only [advance,site,ready,found,local_,Option.isSome_none,Bool.false_eq_true,↓reduceIte,bind,Except.bind,pure,Except.pure]
    rfl
  obtain ⟨out,ran,pref⟩ := worker
  have done := under ran saved stack
  change Segment p pol _ (saved :: stack) m ⟨q,_,restoreArgs (moveArgs s args) args out⟩ stack m at done
  rw [pref.restore covers] at done
  exact .cons first done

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
    | cons step _ ih => exact .cons (by rw [ParallelReturn.advance_with_caller,step]; rfl) ih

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
