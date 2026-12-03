-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Protocols.Native.Scope

/-! The allowed destinations of a protected entry and of its
    worker trampoline. The host can deliver a pending request upon
    restoration, after the complete ordered region. -/
namespace ViveProofs.Protocols.Native

open Vive.Core.Native.Mask

def initial (prior pending : Bool) : State := {enabled := prior,pending}

def entry (h : Host) (guard : Guard) (prior pending : Bool) :=
  (initial prior pending).arrive h (.disable guard)

def enters (h : Host) (guard : Guard) (prior pending : Bool) :=
  !(entry h guard prior pending).interrupted h (.disable guard) && h.disable

def afterEntry (h : Host) (guard : Guard) (prior pending : Bool) (body : Region) :=
  waiting h body (entry h guard prior pending).pending

private theorem dispatch (h : Host) (g : Guard) (body : Region) (tail : List Statement) :
    run h (initial prior pending) (.disable g :: body.steps ++ tail) =
      let arrived := entry h g prior pending
      if arrived.interrupted h (.disable g) then finish arrived .cancelled
      else if h.disable then
        (run h {enabled := false,pending := afterEntry h g prior pending body,saved := prior} tail).record
          (visits body h.acquire)
      else finish arrived (failure g) := by
  simp only [List.cons_append,run,entry,afterEntry,initial,State.arrive,region]

/-- The first opportunity for delivery inside a protected invocation
    is the transition that restores an enabled caller. -/
def restored (h : Host) (prior queued : Bool) (ret : String) : Report :=
  let pending := queued || h.request .restore
  if h.restore then
    let pending := pending || h.request (.finish ret)
    let cancel := prior && pending && h.deliver (.finish ret)
    {enabled := prior,pending,exit := if cancel then .cancelled else .returned ret}
  else {enabled := false,pending,exit := .aborted}

private theorem restore (h : Host) (ret : String) :
    run h {enabled := false,pending,saved := prior} [.restore,.finish ret] = restored h prior pending ret := by
  simp only [run,State.arrive,State.interrupted,Bool.false_and,Bool.false_eq_true,↓reduceIte,restored]
  split <;> (try split) <;> rfl

theorem parent_spec (h : Host) (prior pending : Bool) (body : Region) :
    run h (initial prior pending) (parent declined result body) =
      let start := entry h (.parent declined) prior pending
      if start.interrupted h (.disable (.parent declined)) then finish start .cancelled
      else if h.disable then
        (restored h prior (afterEntry h (.parent declined) prior pending body) result).record (visits body h.acquire)
      else finish start (.refused declined) := by
  simp only [parent,dispatch,restore,failure]

theorem child_spec (h : Host) (prior pending : Bool) (body : Region) :
    run h (initial prior pending) (child body) =
      let start := entry h .child prior pending
      if start.interrupted h (.disable .child) then finish start .cancelled
      else if h.disable then
        {enabled := false,pending := afterEntry h .child prior pending body || h.request (.finish "NULL"),
         exit := .returned "NULL",visits := visits body h.acquire}
      else finish start .aborted := by
  rw [child,dispatch]
  simp [run,State.arrive,State.interrupted,finish,Report.record,failure]

theorem protected_return (ok : enters h (.parent declined) prior pending) :
    run h (initial prior pending) (parent declined result body) =
      (restored h prior (afterEntry h (.parent declined) prior pending body) result).record (visits body h.acquire) := by
  obtain ⟨no,disabled⟩ := Bool.and_eq_true_iff.mp ok
  simp only [Bool.not_eq_true'] at no
  simp [parent_spec,no,disabled]

theorem restored_prior (ok : enters h (.parent declined) prior pending) (works : h.restore) :
    (run h (initial prior pending) (parent declined result body)).enabled = prior ∧
      (run h (initial prior pending) (parent declined result body)).visits = visits body h.acquire := by
  simp [protected_return ok,Report.record,restored,works]

private theorem held (h : Host) (r : Region) : waiting h r true = true := by
  have : ∀ ops : List Statement, ops.foldl (fun p op => p || h.request op) true = true := by
    intro ops; induction ops with
    | nil => rfl
    | cons head tail ih => simp [ih]
  exact this _

theorem kept_disabled {h : Host} (disabled : h.disable) (restore_ : h.restore) :
    run h (initial false true) (parent declined result body) =
      {enabled := false,pending := true,exit := .returned result,visits := visits body h.acquire} := by
  rw [parent_spec]
  simp [disabled,restore_,entry,initial,State.arrive,State.interrupted,afterEntry,
    held,restored,Report.record]

theorem after_publication (ok : enters h (.parent declined) prior pending)
    (cancelled : (run h (initial prior pending) (parent declined result body)).exit = .cancelled) :
    h.restore = true ∧ prior = true ∧
      (run h (initial prior pending) (parent declined result body)).visits = visits body h.acquire := by
  rw [protected_return ok] at cancelled
  cases r : h.restore <;> cases prior <;> simp [Report.record,restored,r] at cancelled
  exact ⟨rfl,rfl,(restored_prior ok r).2⟩

end ViveProofs.Protocols.Native
