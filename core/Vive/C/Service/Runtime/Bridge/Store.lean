-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Cells

/-!
# Writing the caller's output location

A successful store through an automatic pointer, owner handle
or interior reference preserves the service protocol state.
-/
namespace Vive.C.Service.Runtime

open Body (World)

def Stable (w z : World) :=
  z.libraries = w.libraries ∧ z.tx = w.tx ∧ z.pending = w.pending ∧ z.tickets = w.tickets ∧ z.first = w.first

private theorem written (ok : Body.Objects.put w ts base idx data = some z) : Stable w z := by
  cases base <;> try contradiction
  case automatic => cases ok; simp [Stable]
  case elements =>
    obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp ok
    cases done
    simp [Stable]
  case owned =>
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp ok
    obtain ⟨_,_,done⟩ := Option.bind_eq_some.mp ok
    cases done
    simp [Stable]

private theorem overwrite (ok : Body.Objects.overwrite ts w l bytes = some z) : Stable w z := by
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp ok
  obtain ⟨⟨_,_⟩,_,ok⟩ := Option.bind_eq_some.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp ok
  exact written ok

theorem stored (ok : Body.set w f i value = some z) : Stable w z := by
  unfold Body.set at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp ok
  dsimp only at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp ok
    cases ok
    simp [Stable]
  · obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp ok
    obtain ⟨_,_,ok⟩ := Option.bind_eq_some.mp ok
    exact overwrite ok

end Vive.C.Service.Runtime
