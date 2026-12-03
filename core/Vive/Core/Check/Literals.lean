-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLiterals.Issuance
import Vive.Core.Check.Origin

namespace Vive.Core
open ByteLiterals

theorem ByteLiterals.Interned.inherit (h : Interned p) : Interned (Methods.inheritPromises p) := by
  unfold Methods.inheritPromises
  split <;> try exact h
  simp only [pure_bind]
  split <;> try exact h
  simp only [Id.run, bind, pure]
  intro q member
  obtain ⟨a, hit, rfl⟩ := List.mem_map.mp member
  split <;> exact h a hit

theorem ByteLiterals.Interned.decline (h : Interned p) : Interned p.declineAssembly := by
  intro q member
  obtain ⟨a, hit, rfl⟩ := List.mem_map.mp member
  unfold CheckedProc.declineAssembly
  split <;> exact h a hit

theorem Admission.Origin.Produces.interned {o : Admission.Origin} (h : o.Produces p concrete excluded checked) :
    Interned checked := by
  rw [h.image]
  exact (intern_issued o.raw).inherit

theorem check_interned (ok : check p = .ok checked) : Interned checked := by
  obtain ⟨_, made⟩ := check_bodies ok
  exact made.interned

theorem KeyLower.ConcreteImage.recheck_interned {i : KeyLower.ConcreteImage} (ok : i.recheck = .ok checked) :
    Interned checked := by
  obtain ⟨_, made⟩ := i.recheck_bodies ok
  exact made.interned

end Vive.Core
