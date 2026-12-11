-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Action
import ViveProofs.Concurrency.Confluence.Bytes

/-! Writes require independence only against other currently enabled
    workers. A frame-local instruction commutes with every action on
    the shared store, even an action that can alter allocator state. -/
namespace ViveProofs.Concurrency.Interference
open Vive.Core Reference
open Confluence (Thread Job)

def Compatible (m : Memory) (a b : Thread) := ∀ {x y}, a.write = some x → b.write = some y → x.view.region.valid m.regions → x.compatible y

theorem Commute.symm (c : Commute f a b m) : Commute f b a m := by
  intro _ _ _ _ x y
  obtain ⟨z,left,right⟩ := c y x
  exact ⟨z,right,left⟩

theorem Commute.frame {a : Thread} (allowed : a.eligible) (quiet : a.write = none) :
    Commute (advance p cfg policy) a b m := by
  intro _ _ _ after x y
  have same := vary allowed x
  simp only [quiet,Confluence.apply,Option.elim_none] at same
  subst_vars
  exact ⟨after,y,by simpa [quiet,Confluence.apply] using replay allowed x after⟩

theorem Commute.stores {a b : Thread} (left : a.eligible) (right : b.eligible) (ok : Compatible m a b) :
    Commute (advance p cfg policy) a b m := by
  intro _ _ _ _ x y
  have le := vary left x
  have re := vary right y
  subst_vars
  have second := replay left x (Confluence.apply m b.write)
  refine ⟨_,replay right y (Confluence.apply m a.write),?_⟩
  rw [second]
  cases a_ : a.write <;> cases b_ : b.write <;> try rfl
  simp only [Confluence.apply,Option.elim_some,Confluence.Field.commute_present (ok a_ b_)]

end ViveProofs.Concurrency.Interference
