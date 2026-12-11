-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Shield

/-!
# The process exit produced by refused mandatory creation

A conditionally launched fork branches to its refusal continuation.
A nonblocking total fork can call both arms serially. A required
pthread exits with status 70 when creation fails. The checker
traces this outcome to the selected statement in the generated
C body and verifies its immediate propagation through scopes.
-/
namespace Vive.C.Service.Body.Scheduling

namespace Failure

def mandatory (task : Option Task) : Bool :=
  (task.bind Task.creation?).any (·.mode == .required)

private theorem optional (task : Task) (no : task.mayStart = false) :
    (task.locate path).bind Task.creation? = none := by
  induction task generalizing path with
  | joined scope l r left right =>
    cases path with
    | nil => rfl
    | cons side tail =>
      have both := Bool.or_eq_false_iff.mp no
      cases side <;> first | exact left both.1 | exact right both.2
  | active | part =>
    cases path <;> first | rfl | (simpa [Task.mayStart,Task.locate] using no)
  | queued | done | exit | blocked => cases path <;> rfl

def refused (s : State) (decision : Nat × Bool) : Bool :=
  !decision.2 && mandatory (s.1.locate (s.1.route decision.1))

theorem no_creation (no : s.1.mayStart = false) : refused s decision = false := by
  simp only [refused,mandatory,optional _ no,Option.any,Bool.and_false]

def halted (s : State) := s.1 matches .exit 70

private def follows (early : Bool) (s : State) : Option Turn → Bool
  | some turn => halted (turn.apply s) == early
  | none => true

def check (defs : Definitions) (s : State) (started : Bool) : Bool :=
  s.1.selectors.all fun i =>
    every (follows (halted s || refused s (i,started)) s) (visit defs i started s.2 s.1)

def Rule (defs : Definitions) (s : State) (started : Bool) :=
  ∀ cfg i t, (step defs i started s).run cfg = some t → halted t = (halted s || refused s (i,started))

theorem rule (ok : check defs s started) : Rule defs s started := by
  intro cfg i t taken
  obtain ⟨j,mem,eq,_,path⟩ := representative_path (defs := defs) (started := started) (w := s.2) s.1 i
  have hit := List.all_eq_true.mp ok j mem
  have same : refused s (j,started) = refused s (i,started) := by simp only [refused,path]
  simp only [same,eq] at hit
  have good := run_ok (cfg := cfg) hit
  rw [step,Effect.run_map] at taken
  obtain ⟨turn,ran,rfl⟩ := Option.map_eq_some'.mp taken
  rw [ran] at good
  exact of_decide_eq_true good

theorem never_stopped (h : s.1.stopped) : refused s choice = false := by
  rcases s with ⟨task,w⟩
  cases task <;> simp_all [Task.stopped,refused,Task.route,Task.locate,mandatory,Task.creation?]

theorem exit_iff : halted s ↔ s.1 = .exit 70 := by
  unfold halted
  split <;> simp_all
end Failure

end Vive.C.Service.Body.Scheduling
