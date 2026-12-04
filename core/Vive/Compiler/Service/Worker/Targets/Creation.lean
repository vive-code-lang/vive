-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Service.Worker.Targets

/-!
# Common creation guarantee at a chosen observation mode

Expose a common field when each selected optimization and word
profile has the same evidence. The family retains the precise proof for each
individual target.
-/
namespace Vive.Compiler.Service.Worker.Targets

open C.Service (Profile)
namespace Family
variable {c : Product p trusted opts}

def startup (all : Family c) (observe := true) :=
  let first := (all {observe}).creation.kind
  if (Profile.all.filter (·.observe == observe)).all (fun t => (all t).creation.kind == first) then first else .assumed

def creation (all : Family c) (t : Profile) : (startup all t.observe).Evidence c (backendFor c.unit t) .fine := by
  unfold startup
  dsimp only
  split
  · rename_i every
    have mem : t ∈ Profile.all.filter (·.observe == t.observe) := by simp [t.listed]
    have same := List.all_eq_true.mp every t mem
    rw [beq_iff_eq] at same
    rw [←same]
    exact (all t).creation.certificate
  · exact ()

def independent (all : Family c) (t : Profile) (ok : startup all t.observe = .independent) :
    Schedules.Independent c (backendFor c.unit t) := by
  have seen := creation all t
  rw [ok] at seen
  exact seen

def admission (all : Family c) (t : Profile) (ok : startup all t.observe = .admission) :
    Outcomes.ByAdmission c (backendFor c.unit t) := by
  have seen := creation all t
  rw [ok] at seen
  exact seen

def solo (all : Family c) (t : Profile) (ok : startup all t.observe = .solo) (choose : Nat → Nat × Bool) :
    Certificate c (startingAt .effect choose) (backendFor c.unit t) := by
  have seen := creation all t
  rw [ok] at seen
  exact Certificate.starting seen choose
end Family

end Vive.Compiler.Service.Worker.Targets
