-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.Fault
import ViveProofs.Surface.Traces

/-! Recover the stack of worker names from the finite Reference trace.
    Each call action names its target. Its effect on the frame depth
    distinguishes entry from a refused window or an external reply. -/
namespace ViveProofs.Diagnostics
open Vive.Core Reference Reference.Machine

def workers : Next → List String
  | .stop .. => []
  | .next f ks _ => f.proc.decl.name :: ks.map (·.caller.proc.decl.name)

private def update (names : List String) (event : Surface.Event σ) :=
  match event.after with
  | .finished .. => []
  | .active _ stack _ =>
    match event.action with
    | .ret _ => names.tail
    | .op (.call name ..) => if stack.length = names.length then name :: names else names
    | _ => names

private theorem ordinary_op (op : Op) (f : Frame) (ks : List Continuation) (pc slots m) (host : σ) :
    update (workers (.next f ks before))
      ⟨.op op, Surface.snapshot (.next {f with pc,slots} ks m), host⟩ =
    workers (.next {f with pc,slots} ks m) := by
  simp only [update,Surface.snapshot,workers]
  split <;> simp_all

private theorem updated (ran : Provider.Step p policy oracle f ks m state next host) :
    workers next = match Surface.action f.proc.code[f.pc]? with
      | some action => update (workers (.next f ks m)) ⟨action,Surface.snapshot next,host⟩
      | none => workers (.next f ks m) := by
  cases ran with
  | foreign call =>
    cases call with
    | dispatch site _ _ _ _ =>
      simp [site,Surface.action,workers,update,Surface.snapshot,Provider.resume]
  | ordinary step =>
    cases InstructionStep.observed step with
    | fault site => simp [site,Surface.action,workers,update,Surface.snapshot]
    | jump site => simp [site,Surface.action,workers]
    | ret site =>
      cases ks <;> simp [site,Surface.action,workers,update,Surface.snapshot]
    | op site _ =>
      simp only [site,Surface.action,ordinary_op]
    | refused site _ =>
      simp [site,Surface.action,workers,update,Surface.snapshot]
    | call site _ found _ =>
      have key := List.find?_some found
      simp only [beq_iff_eq] at key
      simp [site,Surface.action,workers,update,Surface.snapshot,frame,key]

private theorem recovers (path : Surface.Path p policy oracle first before events last final) :
    workers last = events.foldl update (workers first) := by
  induction path with
  | nil => rfl
  | step step _ ih =>
    rw [ih,updated step]
    unfold Surface.record
    split <;> simp_all

/-- If source and target start at the same symbol and have produced
    the same trace, the names of their current and suspended workers agree. -/
theorem stack_eq (left : Surface.Path p policy impl a start events b last)
    (right : Surface.Path q policy model x init events y final)
    (same : workers a = workers x) : workers b = workers y := by
  rw [recovers left,recovers right,same]

end ViveProofs.Diagnostics
