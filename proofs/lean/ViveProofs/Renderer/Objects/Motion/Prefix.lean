-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Motion.Step

namespace ViveProofs.Renderer.Objects.Motion
open Vive.C.Objects.Motion
open Vive.C.Objects.Machine (Slots Code Frame)
open Vive.C.Scalar (Invocation)
open Vive.C.Objects.Group (Route)

open Vive.C.Objects.Group (advance)

private theorem split (tick : W → Frame → List (Vive.C.Objects.Group.Saved W) → Vive.C.Objects.Group.Next W)
    (m n : Nat) (x : Vive.C.Objects.Group.Next W) :
    advance tick (m+n) x = advance tick m (advance tick n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    cases x with
    | go w f ks => exact ih (tick w f ks)
    | undefined | fault | returned => cases m <;> rfl

private theorem hotAdd (i j : Nat) : moving hot base (i+j) x = moving hot base i (moving hot base j x) := split _ _ _ _
private theorem coldAdd (i j : Nat) : baseline cold base (i+j) y = baseline cold base i (baseline cold base j y) := split _ _ _ _

variable (all : Catalog hot cold)
include all

theorem expand (h : Together x y) (fuel : Nat) :
    ∃ k, fuel ≤ k ∧ k ≤ 2*fuel ∧ Together (moving hot base k x) (baseline cold base fuel y) := by
  induction fuel generalizing x y with
  | zero => exact ⟨0,by omega,by omega,h⟩
  | succ n ih =>
    rcases paired (base := base) all h with one | ⟨_,two⟩
    · obtain ⟨m,lo,hi,ok⟩ := ih one
      exact ⟨m+1,by omega,by omega,by rw [hotAdd m 1,coldAdd n 1]; exact ok⟩
    · obtain ⟨m,lo,hi,ok⟩ := ih two
      exact ⟨m+2,by omega,by omega,by rw [hotAdd m 2,coldAdd n 1]; exact ok⟩

theorem compress (h : Together x y) (fuel : Nat) :
    ∃ k, k ≤ fuel ∧ fuel ≤ 2*k+1 ∧ Together (moving hot base fuel x) (baseline cold base k y) := by
  induction fuel using Nat.strongRecOn generalizing x y with
  | ind fuel ih =>
    cases fuel with
    | zero => exact ⟨0,by omega,by omega,h⟩
    | succ n =>
      rcases paired (base := base) all h with one | ⟨first,two⟩
      · obtain ⟨m,lo,hi,ok⟩ := ih n (by omega) one
        exact ⟨m+1,by omega,by omega,by rw [hotAdd n 1,coldAdd m 1]; exact ok⟩
      · cases n with
        | zero => exact ⟨0,by omega,by omega,first⟩
        | succ n =>
          obtain ⟨m,lo,hi,ok⟩ := ih n (by omega) two
          exact ⟨m+1,by omega,by omega,by rw [hotAdd n 2,coldAdd m 1]; exact ok⟩

end ViveProofs.Renderer.Objects.Motion
