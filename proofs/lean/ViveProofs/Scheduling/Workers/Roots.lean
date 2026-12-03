-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Concurrency.Admission
import Vive.Core.Result

namespace ViveProofs.Scheduling.Workers
open Vive.Surface Vive.Surface.Concurrency

/-- The scope checks supply the exact initial worklist consumed by
    transitive worker admission. -/
theorem validate_iff (m : CheckedModule) :
    validate m = .ok () ↔ ∃ roots, taskRoots m = .ok roots ∧ checkWorkers m roots = .ok () := by
  constructor
  · intro h
    exact Vive.Core.Result.bind_ok h
  · rintro ⟨roots,collect,check⟩
    unfold validate
    rw [collect]
    exact check

theorem validated_roots (ok : validate m = .ok ()) : ∃ roots, taskRoots m = .ok roots := by
  obtain ⟨roots,collect,_⟩ := (validate_iff m).mp ok
  exact ⟨roots,collect⟩

end ViveProofs.Scheduling.Workers
