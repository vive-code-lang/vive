-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.Project.Code

namespace ViveProofs.Libraries.Resident.Cached

open Vive.Core Reference Library IndexedSort

namespace Project

variable {p : Checked} {pol : RunPolicy} {q : CheckedProc} {w : Window} {spec : KeySpec}
  (g : Layout p q) (valid : w.Valid w.initial) (proj : Instance p g.method_.proc pol w spec)

include g in
private theorem place {xs : Storage} (k : Value) (room : xs.size < w.n) (call : spec (w.read w.initial xs.size) start (some k) next_)
    (more : ∀ s, PC p pol q 2 next_ (state w (xs.push (pair k)) s) (result w spec (xs.push (pair k)) next_)) (s : Bank) :
    PC p pol q 6 next_ ((state w xs s).set 8 (some k)) (result w spec xs start) := by
  let input := (state w xs s).set 8 (some k)
  let mid := input.set 9 (some (.record []))
  let prepared := ((state w xs s).set 9 none).set 5 (some (pair k))
  refine At.advance (g.body.site 6) (ok := true) (t := mid) (after := next_) rfl ?_
  refine At.advance (g.body.site 7) (ok := true) (t := prepared) (after := next_) rfl ?_
  refine insert (g.body.site 8) (v := pair k) rfl rfl room ?_
  have eq : xs.size.toUInt64 + 1 = (xs.push (pair k)).size.toUInt64 := by simp
  refine At.compute (g.body.site 9) 6 eq rfl (At.jump (g.body.site 10) ?_)
  refine At.weaken (At.rebase more rfl) ?_
  intro ok fields after post
  obtain ⟨b,ys,pass,out,r⟩ := post
  exact ⟨b,ys,pass,out,.next room call r⟩

include valid proj

private theorem read (xs : Storage) (m : Memory) (low : xs.size ≤ w.n) (s : Bank) :
    PC p pol q 2 m (state w xs s) (result w spec xs m) := by
  refine At.lt (g.body.site 2) (Nat.lt_of_le_of_lt low w.sized) w.sized rfl rfl ?_ ?_
  · intro inside
    let x := w.read w.initial xs.size
    obtain ⟨_,v,t,ran,post⟩ := proj _ inside m
    refine borrow (g.body.site 3) valid inside rfl rfl ?_
    refine At.call g.method_ (g.body.site 4) (·.set 8 v) ran rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    cases v with
    | none =>
      rw [g.returns (refusal ran)]
      refine dropRef (g.body.site 13) x rfl ?_
      refine At.write (g.body.site 14) 4 0 rfl ?_
      exact At.finish (g.body.site 15) (args w xs (some false)) rfl ⟨false,xs,rfl,rfl,.declined inside post⟩
    | some k =>
      refine dropRef (g.body.site 5) x rfl ?_
      have count : (xs.push (pair k)).size ≤ w.n := by rw [Array.size_push]; exact inside
      exact At.rebase (place g k inside post (read _ t count)) rfl
  · intro stop
    refine At.write (g.body.site 11) 4 1 rfl ?_
    exact At.finish (g.body.site 12) (args w xs (some true)) rfl ⟨true,xs,rfl,rfl,.done (by omega)⟩
termination_by w.n-xs.size
decreasing_by rw [Array.size_push]; omega

/-- A fresh key buffer has capacity for all original positions.
    Placement succeeds for every projected key; the pending slot is
    vacant at return. The complete bit records projection refusal. -/
theorem worker : ∃ fuel b ys after, Returns p pol fuel (Machine.frame q (args w #[] none)) m true
    (args w ys (some b)) after ∧ Reads w spec #[] m b ys after := by
  have output : Produces p pol (Machine.frame q (args w #[] none)) m (result w spec #[] m) := by
    refine Produces.start g.body (s := base w #[] Bank.empty) (n := 11) ?_ rfl
    refine At.write (g.body.site 0) 10 w.n.toUInt64 rfl ?_
    refine At.write (g.body.site 1) 6 0 rfl ?_
    exact At.rebase (read g valid proj #[] m (Nat.zero_le _)) rfl
  obtain ⟨_,_,_,after,ran,b,ys,rfl,rfl,post⟩ := output
  exact ⟨_,b,ys,after,ran,post⟩

end Project

end ViveProofs.Libraries.Resident.Cached
