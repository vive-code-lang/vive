-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Shield
import Vive.C.Service.Body.Scheduling.Selectors

/-!
# Checking each possible edge of an effect schedule

A property of a selected lane and its successor can depend on the
current transport setting. Use the same answer in both the worker
transition and the test when the turn reads that setting.
-/
namespace Vive.C.Service.Body.Scheduling

namespace Edges
open Vive.Runtime.Service (RunOptions)

inductive Question where
  | deliver
  | channel
  | creation

def Question.answer (cfg : RunOptions) (b : Bool) : Question → Bool
  | .deliver => cfg.deliver
  | .channel => cfg.channelIO
  | .creation => b

def answers (q : Question) (b : Bool) (test : Bool → α → Bool) (e : Effect α) : Bool :=
  match q,e with
  | .creation,_ => every (test b) e
  | .channel,.channel f => test false (f false) && test true (f true)
  | .deliver,.submit f => test false (f false false) && test false (f false true) && test true (f true false) && test true (f true true)
  | _,_ => every (fun v => test false v && test true v) e

theorem actual (cfg : RunOptions) (ok : answers q b test e) : test (q.answer cfg b) (e.run cfg) := by
  unfold answers at ok
  split at ok
  · exact run_ok ok
  · cases io : cfg.channelIO <;> simp_all [Question.answer,Effect.run]
  · cases bit : cfg.deliver <;> cases ack : cfg.ack <;> simp_all [Question.answer,Effect.run]
  · have combine := run_ok (cfg := cfg) ok
    have both := Bool.and_eq_true_iff.mp combine
    cases q.answer cfg b <;> simp_all

abbrev Check := State → Path → Bool → State → Bool

def verify (q : Question) (test : Check) (defs : Definitions) (s : State) (b : Bool) :=
  s.1.selectors.all fun i =>
    answers q b (fun v turn => turn.all (test s (s.1.route i) v ∘ Turn.apply s)) (visit defs i b s.2 s.1)

def all (q : Question) (test : Check) (defs : Definitions) (s : State) :=
  verify q test defs s true && verify q test defs s false

theorem sound (ok : all q test defs s) (ran : (step defs i b s).run cfg = some t) :
    test s (s.1.route i) (q.answer cfg b) t := by
  have use_ : verify q test defs s b := by cases b <;> simp_all [all]
  obtain ⟨j,mem,eq,_,path⟩ := representative_path (defs := defs) (started := b) (w := s.2) s.1 i
  have check := List.all_eq_true.mp use_ j mem
  simp only [path,eq] at check
  have hit := actual cfg check
  rw [step,Effect.run_map] at ran
  obtain ⟨turn,got,rfl⟩ := Option.map_eq_some'.mp ran
  rw [got] at hit
  exact hit

end Edges

end Vive.C.Service.Body.Scheduling
