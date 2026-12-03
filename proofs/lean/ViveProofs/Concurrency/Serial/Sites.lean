-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Serial.Invocation
import ViveProofs.Concurrency.Interference.Action

/-! Replayable dispatch sites have two recognized calls. A mandatory
    fork has the same serial entry on both launch edges. -/
namespace ViveProofs.Concurrency.Serial
open Vive.Core Reference Machine

def legal : CheckedProc → Nat → Bool := fun q pc =>
  match q.code[pc]? with
  | some (.step .joinStart y n) =>
      (Parallel.site q pc).isOk && Interleaving.serialGate q.decl.body[pc]!.totalFork y n
  | some (.step .choice ..) => false
  | _ => true

def replayable (p : Checked) := guarded p && p.procs.all fun q => (List.range q.code.size).all (legal q)

theorem replayable.site {q : CheckedProc} {pc : Nat} (ok : replayable p) (member : q ∈ p.procs) (hit : q.code[pc]? = some ins) :
    legal q pc :=
  List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 q member) pc (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hit).1)

theorem replayable.fork {q : CheckedProc} {pc : Nat} (ok : replayable p) (member : q ∈ p.procs)
    (hit : q.code[pc]? = some (.step .joinStart y n)) :
    ∃ site, Parallel.site q pc = .ok site ∧ Interleaving.serialGate q.decl.body[pc]!.totalFork y n := by
  have h := replayable.site ok member hit
  simp only [legal,hit,Bool.and_eq_true] at h
  cases e : Parallel.site q pc with
  | error _ => simp [e,Except.isOk,Except.toBool] at h
  | ok _ => exact ⟨_,rfl,h.2⟩

end ViveProofs.Concurrency.Serial
