-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Creation

/-!
# Checking each possible edge of an effect schedule

A property of a selected lane and its successor can depend on the
current transport setting. Use the same answer in both the worker
transition and the test when the turn reads that setting.
-/
namespace Vive.C.Service.Body.Scheduling

def every (test : α → Bool) : Effect α → Bool
  | .fixed v => test v
  | .branch f | .channel f | .cancel f | .allocate _ f => test (f false) && test (f true)
  | .submit f => test (f false false) && test (f false true) && test (f true false) && test (f true true)

theorem run_ok (ok : every test e) : test (e.run cfg) := by
  cases e <;> simp only [Effect.run,every,Bool.and_eq_true] at *
  case fixed => assumption
  case branch => cases cfg.branch <;> simp_all
  case channel => cases cfg.channelIO <;> simp_all
  case cancel => cases cfg.cancel <;> simp_all
  case allocate tag f => cases admits cfg tag <;> simp_all
  case submit => cases cfg.deliver <;> cases cfg.ack <;> simp_all

private theorem every_weaken (h : ∀ v, f v = true → g v = true) (ok : every f e) : every g e := by
  cases e <;> simp only [every,Bool.and_eq_true] at ok ⊢
  · exact h _ ok
  all_goals first
    | exact ⟨h _ ok.1,h _ ok.2⟩
    | exact ⟨⟨⟨h _ ok.1.1.1,h _ ok.1.1.2⟩,h _ ok.1.2⟩,h _ ok.2⟩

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

abbrev SelectorCheck := Nat → Bool → State → Bool

/-- Inspect the successor of each selected lane for every deferred answer. -/
def inspect (q : Question) (test : SelectorCheck) (defs : Definitions) (s : State) (b : Bool) :=
  s.1.selectors.all fun i =>
    answers q b (fun v turn => turn.all (test i v ∘ Turn.apply s)) (visit defs i b s.2 s.1)

theorem weaken {f g : SelectorCheck} (h : ∀ i t, f i b t → g i b t)
    (ok : inspect .creation f defs s b) : inspect .creation g defs s b := by
  apply List.all_eq_true.mpr
  intro i mem
  apply every_weaken _ (List.all_eq_true.mp ok i mem)
  intro turn passed
  cases turn
  · rfl
  · exact h _ _ passed

/-- Every actual turn has a checked representative with the same
    parked peers, lane and result. -/
theorem visited (ok : inspect q test defs s b) (ran : (step defs i b s).run cfg = some t) :
    ∃ j, s.1.peers j = s.1.peers i ∧ s.1.route j = s.1.route i ∧ test j (q.answer cfg b) t := by
  obtain ⟨j,mem,eq,peers,path⟩ := representative_path (defs := defs) (started := b) (w := s.2) s.1 i
  have check := List.all_eq_true.mp ok j mem
  simp only [eq] at check
  have hit := actual cfg check
  rw [step,Effect.run_map] at ran
  obtain ⟨turn,got,rfl⟩ := Option.map_eq_some'.mp ran
  rw [got] at hit
  exact ⟨j,peers,path,hit⟩

abbrev Check := State → Path → Bool → State → Bool

def verify (q : Question) (test : Check) (defs : Definitions) (s : State) (b : Bool) :=
  inspect q (fun i => test s (s.1.route i)) defs s b

def all (q : Question) (test : Check) (defs : Definitions) (s : State) :=
  s.1.checkStarts (verify q test defs s)

/-- Channel and delivery queries use the actual option bits. For a
    launch query, the caller relates the representative to its event. -/
theorem sound (ok : all q test defs s) (ran : (step defs i b s).run cfg = some t) :
    test s (s.1.route i) (q.answer cfg (s.1.representativeStart b)) t := by
  have seen := Task.checked_start ok b
  have took : (step defs i (s.1.representativeStart b) s).run cfg = some t := by
    simpa only [step,visit_start] using ran
  obtain ⟨_,_,path,hit⟩ := visited seen took
  simpa only [path] using hit

end Edges

end Vive.C.Service.Body.Scheduling
