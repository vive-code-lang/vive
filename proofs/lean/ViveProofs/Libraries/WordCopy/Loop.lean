-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.WordCopy.Code

namespace ViveProofs.Libraries.WordCopy

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {x : Input} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

theorem backward (g : Layout q) (ok : fits x.w x.src x.dst x.n) (dir : x.src ≤ x.dst)
    (u : Indices) (j : Nat) (low : j ≤ x.n) (suffix : Copied x.w u x.src x.dst j x.n) :
    x.Runs p pol q m 9 (x.cursor u 6 j) := by
  induction j generalizing u with
  | zero =>
    intro s
    refine At.test (g.down.site 9) true rfl ?_
    refine At.jump (g.down.site 17) ?_
    exact At.finish (g.down.site 27) (x.fields u) rfl ⟨u,rfl,rfl,.done ok suffix⟩
  | succ j ih =>
    have := x.fit
    have := x.width
    have := suffix.size
    have := ok.1
    have := ok.2
    have fit : j+1 < UInt64.size := by omega
    intro s
    refine Resident.testEq (g.down.site 9) (j:=0) rfl rfl fit (by decide) (by omega) ?_
    intro _
    refine Resident.testLE (g.down.site 10) (i:=1) (by decide) fit rfl rfl ?_ (by omega)
    intro _
    have dec : (j+1).toUInt64 - 1 = j.toUInt64 := by
      have h := subtract (show 1 ≤ j+1 by omega)
      rw [Nat.add_sub_cancel] at h
      exact h
    refine At.bin (g.down.site 11) dec rfl ?_
    refine At.bin (g.down.site 12) (add x.dst j) rfl ?_
    refine At.bin (g.down.site 13) (add x.src j) rfl ?_
    refine Indices.load (g.down.site 14) u (i:=x.src+j) rfl rfl (by omega) (by omega) ?_
    refine Indices.store (g.down.site 15) u (i:=x.dst+j) (j:=u.map (x.src+j)) rfl rfl rfl (by omega) (by omega) ?_
    refine At.jump (g.down.site 16) ?_
    exact At.rebase (ih _ (by omega) (suffix.back ok dir (by omega))) rfl

theorem forward (g : Layout q) (ok : fits x.w x.src x.dst x.n) (dir : x.dst ≤ x.src)
    (remain : Nat) (u : Indices) (j : Nat) (low : j+remain=x.n) (first : Copied x.w u x.src x.dst 0 j) :
    x.Runs p pol q m 19 (x.cursor u 10 j) := by
  induction remain generalizing j u with
  | zero =>
    have eq : j=x.n := by omega
    subst j
    intro s
    refine At.lt (g.down.site 19) x.fit x.fit rfl rfl (by omega) ?_
    intro _
    exact At.finish (g.down.site 27) (x.fields u) rfl ⟨u,rfl,rfl,.done ok first⟩
  | succ remain ih =>
    have := x.fit
    have := x.width
    have := first.size
    have := ok.1
    have := ok.2
    have fit : j < UInt64.size := by omega
    intro s
    refine At.lt (g.down.site 19) fit x.fit rfl rfl ?_ (by omega)
    intro more
    refine At.bin (g.down.site 20) (add x.dst j) rfl ?_
    refine At.bin (g.down.site 21) (add x.src j) rfl ?_
    refine Indices.load (g.down.site 22) u (i:=x.src+j) rfl rfl (by omega) (by omega) ?_
    refine Indices.store (g.down.site 23) u (i:=x.dst+j) (j:=u.map (x.src+j)) rfl rfl rfl (by omega) (by omega) ?_
    have width : x.n < 18446744073709551616 := x.fit
    refine Resident.testLE (g.down.site 24) (j:=18446744073709551614) fit (by decide) rfl rfl ?_ (by omega)
    intro _
    refine At.bin (g.down.site 25) (add j 1) rfl ?_
    refine At.jump (g.down.site 26) ?_
    exact At.rebase (ih _ _ (by omega) (first.forward ok dir more)) rfl

end ViveProofs.Libraries.WordCopy
