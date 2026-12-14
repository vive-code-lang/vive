-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Cached.WordPlanner.Runs.Code

namespace ViveProofs.Libraries.Resident.Cached.WordPlanner

open Vive.Core Reference Library IndexedSort

namespace Runs

open KeySort (Rows)
open Stable.NaturalRun (before Chain Span)
open Radix (words IsWord)

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory} {v : Rows} {first : Nat}
  (g : Layout p q) (key : IsWord v)

include g key

private theorem advance (k : Nat) (low : first < k) (lt : k < v.n) (back : Bool)
    (encountered : Chain v.order v.values back first (k+1)) (s : Bank) :
    PC p pol q v m first 7 (step v first k back s) := by
  have room := Nat.lt_of_le_of_lt (show k+1 ≤ v.n from lt) v.limit
  have width : min (first+2) v.n ≤ k+1 := by omega
  refine At.bin (g.body.site 7) (inc k) rfl ?_
  refine testLE (g.body.site 8) v.limit room rfl rfl ?_ ?_
  · intro no
    refine At.jump (g.body.site 9) ?_
    exact At.rebase (done g ⟨width,lt,by omega,encountered,by omega⟩) rfl
  · intro active
    refine At.set (g.body.site 10) (words v k) rfl ?_
    refine At.clear (g.body.site 11) 7 rfl ?_
    refine g.keyAt.call key (g.body.site 12) (init:=none) active rfl rfl ?_
    refine At.set (g.body.site 13) (words v (k+1)) rfl ?_
    have more (h : Next v (k+1) back) :=
      advance (k+1) (by omega) active back (encountered.next h)
    have stop (h : ¬Next v (k+1) back) :=
      done (pol:=pol) (m:=m) g ⟨width,lt,by omega,encountered,fun _ => h⟩
    cases back with
    | false =>
      refine At.zero (g.body.site 14) 0 rfl (fun _ => ?_) (by simp)
      let x := words v k
      let y := words v (k+1)
      refine At.lt (g.body.site 15) y.toNat_lt x.toNat_lt (by change Except.ok y = _; simp) (by change Except.ok x = _; simp) ?_ ?_
      · intro h; exact At.rebase (stop (fun o => Nat.not_le.mpr h (key.le.mp o))) rfl
      · intro h
        refine At.zero (g.body.site 16) 0 rfl (fun _ => ?_) (by simp)
        exact At.rebase (more (key.le.mpr (Nat.le_of_not_gt h))) rfl
    | true =>
      refine At.zero (g.body.site 14) 1 rfl (by simp) (fun _ => ?_)
      refine At.zero (g.body.site 16) 1 rfl (by simp) (fun _ => ?_)
      refine compare key (i:=k) (k:=k+1) (g.body.site 17) rfl rfl ?_ ?_
      · intro h; exact At.rebase (stop (fun o => o.2 h)) rfl
      · intro le ne; exact At.rebase (more ⟨le,ne⟩) rfl
termination_by v.n-k
decreasing_by change v.n-(k+1) < v.n-k; omega

theorem worker (low : first < v.n) :
    ∃ fuel k back, Returns p pol fuel (Machine.frame q (args v first none none)) m true (args v first (reg k) (reg (flag back))) m ∧
      Span v.order v.values first v.n k back := by
  have ran : Produces p pol (Machine.frame q (args v first none none)) m (answer v m first) := by
    let s := ((Bank.empty.set 0 v.slot).set 1 (reg first)).set 2 (reg v.n)
    refine Produces.start g.body (n:=8) (s:=s) ?_ rfl
    refine At.bin (g.body.site 0) (inc first) rfl ?_
    refine At.set (g.body.site 1) 0 rfl ?_
    have fit := Nat.lt_of_le_of_lt (show first+1 ≤ v.n from low) v.limit
    refine At.lt (g.body.site 2) fit v.limit rfl rfl ?_ ?_
    · intro pair
      refine g.keyAt.call key (g.body.site 3) (init:=none) low rfl rfl ?_
      refine g.keyAt.call key (g.body.site 4) (init:=none) pair rfl rfl ?_
      let x := words v first
      let y := words v (first+1)
      have one (b : Bool) : Chain v.order v.values b first (first+1) := .short (Nat.le_refl _)
      refine At.lt (g.body.site 5) y.toNat_lt x.toNat_lt (by change Except.ok y = _; simp) (by change Except.ok x = _; simp) ?_ ?_
      · intro rev
        have relation : Next v (first+1) true := ⟨key.le.mpr (Nat.le_of_lt rev),fun le => Nat.not_le.mpr rev (key.le.mp le)⟩
        refine At.set (g.body.site 6) 1 rfl ?_
        exact At.rebase (advance g key _ (by omega) pair _ ((one true).next relation)) rfl
      · intro fwd
        have relation : Next v (first+1) false := key.le.mpr (Nat.le_of_not_gt fwd)
        exact At.rebase (advance g key _ (by omega) pair _ ((one false).next relation)) rfl
    · intro small
      have eq : v.n = first+1 := by omega
      have single : Span v.order v.values first v.n (first+1) false := by rw [eq]; exact .short (Nat.le_refl _)
      exact At.rebase (done g single) rfl
  obtain ⟨fuel,_,_,_,proof,k,b,rfl,rfl,rfl,post⟩ := ran
  exact ⟨fuel,k,b,proof,post⟩

end Runs

end ViveProofs.Libraries.Resident.Cached.WordPlanner
