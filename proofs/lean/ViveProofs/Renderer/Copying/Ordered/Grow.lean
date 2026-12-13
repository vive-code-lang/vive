-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Copying.Ordered.Offsets
import ViveProofs.Renderer.Copying.Ordered.Safety
import ViveProofs.Renderer.Copying.Ordered.Periodic

/-! After its first period, the runtime doubles the completed prefix
    or copies exactly the remaining bytes. Each read comes from
    an earlier disjoint part, in either physical direction. -/
namespace ViveProofs.Renderer.Copying.Ordered
open Vive.C.Copying Vive.C.Copying.Ordered

variable {r : Region} {done w d fuel k : Nat}

private def chunk (r : Region) (done : Nat) := min done (r.n-done)
private def block (r : Region) (done n : Nat) : Call := ⟨r.repeatFrom done n,.disjoint⟩

private theorem next (bound : r.n < 2^64) (more : done < r.n) :
    grow positions r w d (fuel+1) done = (grow positions r w d fuel (done+chunk r done)).map
      (List.cons (block r done (chunk r done))) := by
  let c := context r w d done
  let n := chunk r done
  have fit : done+n ≤ r.n := by unfold n chunk; omega
  let ctx := {c with count := n}
  have size_ : c.get positions.size = some n := size bound (Nat.le_of_lt more)
  have to_ : ctx.get positions.target = some (if r.reverse then r.n-done-n else done) := target bound fit
  have from_ : ctx.get positions.source = some (if r.reverse then r.n-n else 0) := source bound (show n ≤ r.n by omega)
  rw [grow,if_neg (show ¬done ≥ r.n by omega)]
  dsimp only
  rw [size_]
  simp only [bind,Option.bind]
  rw [to_]
  simp only [Option.bind]
  rw [from_]
  simp only [Option.bind,Nat.mod_eq_of_lt (show done+n < 2^64 by omega)]
  cases grow positions r w d fuel (done+n) <;> rfl

private theorem complete (bound : r.n < 2^64) (positive : 0 < done) (fit : done ≤ r.n)
    (budget : r.n-done ≤ fuel) (position : done = r.n ∨ done % r.distance = 0) :
    ∃ cs, grow positions r w d fuel done = some cs ∧ Fitted r cs ∧
      ∀ seed heap : Bytes α, Prefix r seed (repeated r seed) done heap →
        Prefix r seed (repeated r seed) r.n (execute expected cs heap) := by
  induction fuel generalizing done with
  | zero =>
    have stop : done = r.n := by omega
    subst done
    exact ⟨[],by rw [grow,if_pos (Nat.le_refl _)],.empty,fun _ _ h => h⟩
  | succ fuel ih =>
    rcases Nat.eq_or_lt_of_le fit with stop | more
    · subst done
      exact ⟨[],by rw [grow,if_pos (Nat.le_refl _)],.empty,fun _ _ h => h⟩
    have period := position.resolve_left (by omega)
    let n := chunk r done
    have nn : n = min done (r.n-done) := rfl
    have fits : done+n ≤ r.n := by omega
    have prev : n ≤ done := by omega
    have pos : done+n = r.n ∨ (done+n) % r.distance = 0 := by
      by_cases h : n = done
      · right
        rw [h,Nat.add_mod,period]
        simp
      · left; omega
    obtain ⟨tail,apply_,safe,finish⟩ := ih (done := done+n) (by omega) fits (by omega) pos
    have legal : Safe r (block r done n) := .reuse fits prev
    refine ⟨block r done n :: tail,by rw [next bound more,apply_]; rfl,Fitted.cons legal safe,?_⟩
    intro seed heap dp
    rw [legal.run bound]
    exact finish _ _ (duplicate dp period fits prev)

theorem doubled (bound : r.n < 2^64) (positive : 0 < r.distance) (fit : r.distance ≤ r.n)
    (sized : doubles r w r.distance) (n : k*w = r.n) :
    Corresponds r (dependent positions r w r.distance) (original (α := α) r w k) := by
  obtain ⟨tail,done,safe,finish⟩ := complete (α := α) (fuel := r.n) (w := w) (d := r.distance)
    bound positive fit (by omega) (.inr (Nat.mod_self _))
  have start : (context r w r.distance 0).get positions.first = some (if r.reverse then r.n-r.distance else 0) := first bound fit
  let p : Call := ⟨r.lane 0 r.distance,.disjoint⟩
  have legal : Safe r p := .seed fit
  refine ⟨p::tail,?_,Fitted.cons legal safe,?_⟩
  · rw [dependent,if_pos sized,start]
    simp only [bind,Option.bind,done]
    rfl
  · intro heap
    rw [legal.run bound]
    exact (finish _ _ (seedPrefix fit)).unique (periodic sized.1 n)

end ViveProofs.Renderer.Copying.Ordered
