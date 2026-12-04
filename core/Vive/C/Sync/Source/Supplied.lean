-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Source.Opening

/-! Construct a driver for either allocation failure or a specified pair of fresh non-null identities. The choice follows the length of the actual provider history. This witnesses attainability of each physical opening, independent of private instruction counts. -/
namespace Vive.C.Sync.Source

open Runtime (Installed Choices State)
open Native (Keys)
variable {h k : State} {lib : Installed text}

def supply (start : Nat) (first second : Option UInt64) : Choices := fun _ _ s =>
  ⟨if s.past.length = start then first else second,true,0,false,none⟩

theorem Received.length (one : Received lib e h n k) : k.past.length = h.past.length+1 := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := one
  rfl

private theorem first_ (h : State) : choice (supply h.past.length a b) h v = a := by simp [choice,supply]

private theorem second_ (one : Received lib e h n k) : choice (supply h.past.length a b) k v = b := by
  simp [choice,supply,one.length]

def Allocation.supply (h : State) : Allocation h.words → Choices
  | .denied => Source.supply h.past.length none none
  | .undone k .. => Source.supply h.past.length (some k) none
  | .acquired x .. => Source.supply h.past.length (some x.token) (some x.count)

theorem Allocation.started (allocation : Allocation h.words) (lib : Installed text) (cfg : Joined.Config) (seed : UInt64) :
    Started lib (allocation.supply h) h cfg seed allocation := by
  cases allocation with
  | denied => exact failure (first_ h)
  | undone t fresh nonzero =>
    obtain ⟨k,one,w⟩ := issued (lib := lib) (n := 0) fresh nonzero (first_ (b := none) h)
    exact undo fresh nonzero one w (second_ one)
  | acquired x free t c =>
    obtain ⟨k,one,w⟩ := issued (lib := lib) (n := 0) free.token t (first_ (b := some x.count) h)
    exact acquire free t c one w (second_ one)

end Vive.C.Sync.Source
