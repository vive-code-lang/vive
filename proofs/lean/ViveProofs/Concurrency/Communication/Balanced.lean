-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Turn

/-! # Equal-length resolution of competing steps

    Two interleavings may temporarily disagree on a status.
    If every critical pair meets at a common state in the same
    number of further steps, a completing run fixes the terminal
    state and the length of every completion. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

open Interference (Chain Normal)

def Balanced (R : α → α → Prop) := ∀ {a b c}, R a b → R a c → ∃ n d, Chain R b n d ∧ Chain R c n d

theorem Balanced.remaining (square : Balanced R) (finish : Chain R a k x) (terminal : Normal R x) (run : Chain R a n b) :
    ∃ l, k = n+l ∧ Chain R b l x := by
  induction k generalizing a b n with
  | zero =>
    cases finish
    obtain ⟨rfl,rfl⟩ := run.terminal terminal
    exact ⟨0,rfl,.stop⟩
  | succ k ih =>
    cases run with
    | stop => exact ⟨_,by omega,finish⟩
    | next take more =>
      cases finish with
      | next first rest =>
        obtain ⟨m,_,l,r⟩ := square first take
        obtain ⟨_,len,path⟩ := ih rest l
        have next := r.append path
        rw [←len] at next
        obtain ⟨_,len,ending⟩ := ih next more
        exact ⟨_,by omega,ending⟩

theorem Balanced.ofDiamond (diamond : Interference.Diamond R) : Balanced R := by
  intro x y z one two
  rcases diamond one two with rfl | ⟨_,a,b⟩
  · exact ⟨0,_,.stop,.stop⟩
  · exact ⟨1,_,.next a .stop,.next b .stop⟩

end ViveProofs.Concurrency.Communication
