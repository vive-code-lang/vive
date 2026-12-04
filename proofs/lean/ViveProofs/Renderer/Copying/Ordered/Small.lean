-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Copying.Ordered.Offsets
import ViveProofs.Renderer.Copying.Ordered.Safety

/-! When two elements overlap at less than one element of displacement,
    each temporary snapshots exactly one input before the matching
    store. The offset increments stop at the end of the range. -/
namespace ViveProofs.Renderer.Copying.Ordered
open Vive.C.Copying Vive.C.Copying.Ordered

variable {r : Region} {fuel i count w d : Nat}

private theorem offset (bound : r.n < 2^64) (fit : i+w ≤ r.n) :
    (context r w d i).get positions.current = some (if r.reverse then r.n-i-w else i) :=
  current bound fit

theorem consecutive (bound : r.n < 2^64) (width : 0 < w) (room : w ≤ 8)
    (total : i+count*w = r.n) (budget : count ≤ fuel) :
    Corresponds r (small positions r w d fuel i) (lanes (α := α) r w count i) := by
  induction count generalizing i fuel with
  | zero =>
    have done : i ≥ r.n := by simp at total; omega
    exact ⟨[],by cases fuel <;> simp [small,done],.empty,fun _ => rfl⟩
  | succ k ih =>
    rw [Nat.succ_mul] at total
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨tail,tailEq,valid,run⟩ := (ih (i := i+w) (fuel := fuel) (by omega) (by omega)).realizes
      let c : Call := ⟨r.lane i w,.temporary⟩
      have fits : i+w ≤ r.n := by omega
      have legal : Safe r c := .lane fits room
      refine ⟨c::tail,?_,Fitted.cons legal valid,?_⟩
      · rw [small,if_neg (show ¬i ≥ r.n by omega),offset bound fits]
        simp only [bind,Option.bind_some,Nat.mod_eq_of_lt (show i+w < 2^64 by omega),tailEq]
        rfl
      · intro heap
        rw [legal.run bound,run]
        rfl

end ViveProofs.Renderer.Copying.Ordered
