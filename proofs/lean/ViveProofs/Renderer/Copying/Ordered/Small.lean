-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Copying.Ordered.Offsets
import ViveProofs.Renderer.Copying.Ordered.Periodic
import ViveProofs.Renderer.Copying.Ordered.Safety

/-! A temporary snapshots each partially overlapping element. At one
    element of displacement the first source cell is disjoint from
    every destination and supplies the entire repeated period. -/
namespace ViveProofs.Renderer.Copying.Ordered
open Vive.C.Copying Vive.C.Copying.Ordered

variable {r : Region} {fuel i count w : Nat}

private theorem snapshots (bound : r.n < 2^64) (width : 0 < w) (room : w ≤ 8)
    (total : i+count*w = r.n) (aligned : i % w = 0) (budget : count ≤ fuel) :
    ∃ cs, small positions r w r.distance fuel i = some cs ∧ Fitted r cs ∧
      (r.distance ≠ w → ∀ heap : Bytes α, execute expected cs heap = lanes r w count i heap) ∧
      (r.distance = w → ∀ seed heap : Bytes α, Prefix r seed (repeated r seed) i heap →
        Prefix r seed (repeated r seed) r.n (execute expected cs heap)) := by
  induction count generalizing i fuel with
  | zero =>
    have done : i = r.n := by simpa using total
    refine ⟨[],by cases fuel <;> simp [small,done],.empty,fun _ _ => rfl,?_⟩
    intro _ _ _ held
    simpa [execute,done] using held
  | succ k ih =>
    rw [Nat.succ_mul] at total
    cases fuel with
    | zero => omega
    | succ fuel =>
      obtain ⟨tail,tailEq,valid,laps,period⟩ := ih (i := i+w) (fuel := fuel) (by omega)
        (by simpa using aligned) (by omega)
      have fit : i+w ≤ r.n := by omega
      have at_ : (context r w r.distance i).get positions.current =
          some (if r.reverse then r.n-i-w else i) := current bound fit
      rw [small,if_neg (show ¬i ≥ r.n by omega),at_]
      simp only [bind,Option.bind_some,Nat.mod_eq_of_lt (show i+w < 2^64 by omega),tailEq]
      by_cases same : r.distance = w
      · let c : Call := ⟨⟨w,r.part r.src 0 w,r.part r.dst i w⟩,.disjoint⟩
        have start : 0+w ≤ r.n := by omega
        have apart : Disjoint w (r.part r.src 0 w) (r.part r.dst i w) := by
          cases rev : r.reverse <;> simp [Disjoint,Region.part,Region.distance,rev] at same ⊢ <;> omega
        have legal : Safe r c := ⟨.inl (within start),within fit,apart⟩
        have first_ : (context r w r.distance 0).get positions.first =
            some (if r.reverse then r.n-r.distance else 0) := first bound (by simpa [context,same] using start)
        refine ⟨c::tail,?_,Fitted.cons legal valid,fun no => (no same).elim,?_⟩
        · simp only [if_pos same,first_]
          rw [same]
          rfl
        · intro _ seed heap held
          rw [legal.run bound]
          apply period same seed
          apply held.step fit start
          intro j h
          simp only [Nat.zero_add]
          rw [held.outside _ (fun _ prev => initial (by omega) (by omega) (by omega))]
          simp [repeated,input,same,Nat.add_mod,aligned,Nat.mod_eq_of_lt h]
      · let c : Call := ⟨r.lane i w,.temporary⟩
        have legal : Safe r c := .lane fit room
        refine ⟨c::tail,by simp only [if_neg same]; rfl,Fitted.cons legal valid,?_,fun yes => (same yes).elim⟩
        intro _ heap
        rw [legal.run bound,laps same]
        rfl

theorem consecutive (bound : r.n < 2^64) (width : 0 < w) (room : w ≤ 8) (total : count*w = r.n) :
    Corresponds r (small positions r w r.distance r.n 0) (original (α := α) r w count) := by
  obtain ⟨cs,parsed,safe,laps,period⟩ := snapshots (α := α) (i := 0) (count := count)
    bound width room (by simpa using total) (by simp) (total ▸ Nat.le_mul_of_pos_right _ width)
  refine ⟨cs,parsed,safe,fun heap => ?_⟩
  by_cases same : r.distance = w
  · exact (period same heap heap .start).unique (periodic (by omega) total)
  · exact laps same heap

end ViveProofs.Renderer.Copying.Ordered
