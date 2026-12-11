-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Resolution

/-!
# Checking each possible edge of an effect schedule

A property of a selected lane and its successor can depend on the
current transport setting. Use the same answer in both the worker
transition and the test when the turn reads that setting. Composing
monitors evaluates the selected turn once for their joint checks.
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

/-- Startup and the selected lane are known before checking a turn.
    A protocol check can also use the channel or delivery setting. -/
inductive Check where
  | fixed (test : State → Bool)
  | channel (test : Bool → State → Bool)
  | deliver (test : Bool → State → Bool)

def Check.run (cfg : RunOptions) : Check → State → Bool
  | .fixed test => test
  | .channel test => test cfg.channelIO
  | .deliver test => test cfg.deliver

private def pass (s : State) (test : State → Bool) (turn : Option Turn) :=
  turn.all (test ∘ Turn.apply s)

def answers (s : State) (test : Check) (e : Effect (Option Turn)) : Bool :=
  match test,e with
  | .fixed ok,_ => every (pass s ok) e
  | .channel ok,.channel f => pass s (ok false) (f false) && pass s (ok true) (f true)
  | .deliver ok,.submit f =>
    pass s (ok false) (f false false) && pass s (ok false) (f false true) &&
    pass s (ok true) (f true false) && pass s (ok true) (f true true)
  | .channel ok,_ | .deliver ok,_ => every (pass s fun t => ok false t && ok true t) e

private theorem either {bit : Bool} {test : Bool → State → Bool} (ok : every (pass s fun t => test false t && test true t) e) :
    pass s (test bit) (e.run cfg) := by
  have both := run_ok (cfg := cfg) ok
  cases turn : e.run cfg
  · rfl
  · simp only [turn,pass,Option.all,Function.comp_apply,Bool.and_eq_true] at both
    cases bit <;> first | exact both.1 | exact both.2

private theorem actual (ok : answers s test e) : pass s (test.run cfg) (e.run cfg) := by
  unfold answers at ok
  split at ok
  · exact run_ok ok
  · cases io : cfg.channelIO <;> simp_all [Check.run,Effect.run]
  · cases bit : cfg.deliver <;> cases ack : cfg.ack <;> simp_all [Check.run,Effect.run]
  all_goals exact either ok

abbrev TurnCheck := Nat → Bool → Effect (Option Turn) → Bool

/-- Compute the deferred effect once for each lane and startup choice. -/
def visitEach (test : TurnCheck) (defs : Definitions) (s : State) (b : Bool) :=
  s.1.selectors.all fun i => test i b (visit defs i b s.2 s.1)

def inspect (test : Nat → Bool → Check) (defs : Definitions) (s : State) :=
  visitEach (fun i b => answers s (test i b)) defs s

theorem weaken {f g : Nat → Bool → State → Bool} (h : ∀ i t, f i b t → g i b t)
    (ok : inspect (fun i b => .fixed (f i b)) defs s b) :
    inspect (fun i b => .fixed (g i b)) defs s b := by
  apply List.all_eq_true.mpr
  intro i mem
  apply every_weaken _ (List.all_eq_true.mp ok i mem)
  intro turn passed
  cases turn
  · rfl
  · exact h _ _ passed

/-- Every actual turn has a checked representative with the same
    parked peers, lane and result. -/
theorem visited (ok : inspect test defs s b) (ran : (step defs i b s).run cfg = some t) :
    ∃ j, s.1.peers j = s.1.peers i ∧ s.1.route j = s.1.route i ∧ (test j b).run cfg t := by
  obtain ⟨j,mem,eq,peers,path⟩ := representative_path (defs := defs) (started := b) (w := s.2) s.1 i
  have check := List.all_eq_true.mp ok j mem
  simp only [eq] at check
  have hit := actual (cfg := cfg) check
  rw [step,Effect.run_map] at ran
  obtain ⟨turn,got,rfl⟩ := Option.map_eq_some'.mp ran
  rw [got] at hit
  exact ⟨j,peers,path,hit⟩

abbrev PathCheck := State → Path → Bool → Check

def onPath (test : PathCheck) (s : State) : TurnCheck :=
  fun i b => answers s (test s (s.1.route i) b)

def all (test : PathCheck) (defs : Definitions) (s : State) :=
  s.1.checkStarts (visitEach (onPath test s) defs s)

/-- Check the chosen lane under its representative startup decision
    and the worker's actual launch configuration. -/
theorem sound (ok : all test defs s) (ran : (step defs i b s).run cfg = some t) :
    (test s (s.1.route i) (s.1.representativeStart b)).run cfg t := by
  have seen : inspect (fun j => test s (s.1.route j)) defs s (s.1.representativeStart b) :=
    Task.checked_start ok b
  have took : (step defs i (s.1.representativeStart b) s).run cfg = some t := by
    simpa only [step,visit_start] using ran
  obtain ⟨_,_,path,hit⟩ := visited seen took
  simpa only [path] using hit

private theorem all_both (a b : α → Bool) (xs : List α) :
    xs.all (fun x => a x && b x) = (xs.all a && xs.all b) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.all_cons,ih]; ac_rfl

def selected (node : Node) (test : TurnCheck) :=
  node.turns.all fun o => test o.lane o.started o.effect

theorem selected_fixed (test) :
    selected (Node.ofState defs (.fixed b) s) test = visitEach test defs s b := by
  simp [selected,Node.ofState,Starts.indices,Offer.at,Starts.select,visitEach,Function.comp_def]

theorem selected_both (test) :
    selected (Node.ofState defs .either s) test = s.1.checkStarts (visitEach test defs s) := by
  cases open_ : s.1.mayStart <;>
    simp [selected,Node.ofState,Starts.indices,open_,Task.checkStarts,visitEach,Offer.at,unpack,all_both,Function.comp_def]

end Edges

/-- Prefix invariants and final observations for every selector and
    independent startup. Several checks can use the same deferred turn. -/
structure Monitor where
  finish : State → Bool := fun _ => true
  before : State → Bool := fun _ => true
  turn : State → Edges.TurnCheck := fun _ _ _ _ => true

namespace Monitor

open Edges (visitEach)

def goal (m : Monitor) (defs : Definitions) : Goal :=
  ⟨m.finish,fun s => m.before s && s.1.checkStarts (visitEach (m.turn s) defs s)⟩

def both (a b : Monitor) : Monitor where
  finish s := a.finish s && b.finish s
  before s := a.before s && b.before s
  turn s i started e := a.turn s i started e && b.turn s i started e

/-- Use the same deferred turns as the frontier expansion. -/
def checks (m : Monitor) (node : Node) :=
  m.before node.state && Edges.selected node (m.turn node.state)

theorem checks_eq (m : Monitor) (s : State) :
    m.checks (Node.ofState defs .either s) = (m.goal defs).always s := by
  rw [checks,Edges.selected_both]
  rfl

private theorem turns_both (a b : Monitor) :
    visitEach ((a.both b).turn s) defs s started =
      (visitEach (a.turn s) defs s started && visitEach (b.turn s) defs s started) :=
  Edges.all_both _ _ _

theorem always_both (a b : Monitor) :
    ((a.both b).goal defs).always s = ((a.goal defs).always s && (b.goal defs).always s) := by
  simp only [goal,Task.checkStarts,turns_both]
  simp only [both]
  cases s.1.mayStart <;> simp only [Bool.not_true,Bool.not_false,Bool.true_or,Bool.false_or,Bool.and_true] <;> ac_rfl

end Monitor

end Vive.C.Service.Body.Scheduling
