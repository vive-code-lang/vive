-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Creation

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

def refused (s : State) (decision : Nat × Bool) : Bool :=
  !decision.2 && mandatory (s.1.locate (s.1.route decision.1))

theorem no_creation (no : s.1.mayStart = false) : refused s decision = false := by
  simp only [refused,mandatory,Task.no_site _ no,Option.any,Bool.and_false]

def halted (s : State) := s.1 matches .exit 70

def Rule (defs : Definitions) (s : State) (started : Bool) :=
  ∀ cfg i t, (step defs i started s).run cfg = some t → halted t = (halted s || refused s (i,started))

theorem never_stopped (h : s.1.stopped) : refused s choice = false := by
  rcases s with ⟨task,w⟩
  cases task <;> simp_all [Task.stopped,refused,Task.route,Task.locate,mandatory,Task.creation?]

theorem exit_iff : halted s ↔ s.1 = .exit 70 := by
  unfold halted
  split <;> simp_all
end Failure

end Vive.C.Service.Body.Scheduling
