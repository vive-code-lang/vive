-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Split

namespace ViveProofs.Libraries.BTree.Repack

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

namespace Queue

variable (t : Size a (h+1) n)

def wire (w : Indices) (a top i : Nat) := w.write (a+10+i) (address top i)

def reserve (w : Indices) (top next i : Nat) :=
  let c := address top i
  (((wire w a top i).write c (t.len i)).write (c+1) (10^h)).write (c+2) (prior a next i)

@[simp] theorem wire_size : (wire w a top i).size = w.size := Indices.size_write
@[simp] theorem reserve_size : (reserve t w top next i).size = w.size := by simp [reserve]

theorem room (sp : Space w a top n) : address top t.width+t.budget t.width ≤ w.size := by
  have := sp.rest
  have := t.capacity
  unfold address
  omega

theorem fits (sp : Space w a top n) (low : i ≤ t.keys) : address top i+20 ≤ w.size ∧ a+10+i < w.size := by
  have := room t sp
  have := t.positive
  have := t.digits
  have := sp.full
  unfold Size.keys at low
  unfold address at *
  omega

theorem next_ (g : Layout q) (x : Source) (sp : Space w a top n) (inside : i < t.keys)
    (more : Runs p pol q m P 54 (queue t x (reserve t w top next i) top k next (i+1))) :
    Runs p pol q m P 54 (queue t x w top k next i) := by
  intro s
  let c := address top i
  let b := wire w a top i
  let f := b.write c (t.len i)
  let u := f.write (c+1) (10^h)
  have same : b.size = w.size ∧ f.size = w.size ∧ u.size = w.size := by simp [b,f,u]
  have hi : c+20 ≤ w.size ∧ a+10+i < w.size := fits t sp (Nat.le_of_lt inside)
  have small : t.keys ≤ 9 ∧ t.extra ≤ 9 := by have := t.digits; have := t.remainder; unfold Size.keys; omega
  have fit := sp.fit
  refine At.lt (g.down.site 54) (show i < UInt64.size by omega) (show t.keys < UInt64.size by omega)
    rfl rfl ?_ (fun no => (no inside).elim)
  intro _
  refine At.write (g.down.site 55) 32 i.toUInt64 rfl ?_
  refine At.bin (g.down.site 56) (add a 10) rfl ?_
  refine At.bin (g.down.site 57) (add (a+10) i) rfl ?_
  refine Indices.store (i:=a+10+i) (j:=c) (g.down.site 58) w rfl rfl rfl hi.2 (by omega) ?_
  refine selectLT (u:=1) (v:=0) (g.down.site 59) (show i < UInt64.size by omega)
    (show t.extra < UInt64.size by omega) rfl rfl rfl rfl ?_
  refine At.bin (g.down.site 60) (add t.base (if i<t.extra then 1 else 0)) rfl ?_
  refine Indices.store (i:=c) (j:=t.len i) (g.down.site 61) b rfl rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.down.site 62) (inc c) rfl ?_
  refine Indices.store (i:=c+1) (j:=10^h) (g.down.site 63) f rfl rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.down.site 64) (add c 2) rfl ?_
  refine Indices.store (i:=c+2) (j:=prior a next i) (g.down.site 65) u rfl rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.down.site 66) (inc a) rfl ?_
  refine At.bin (g.down.site 67) (add (a+1) i) rfl ?_
  refine At.bin (g.down.site 68) (add c 20) rfl ?_
  refine At.bin (g.down.site 69) (inc i) rfl ?_
  refine At.jump (g.down.site 70) ?_
  refine At.rebase more ?_
  unfold queue
  rw [advance,separator]
  rfl

theorem last (g : Layout q) (x : Source) (sp : Space w a top n)
    (more : Runs p pol q m P 11 (x.active (wire w a top t.keys) (address top t.width) k
      (prior a next t.keys) (address top t.keys) (t.len t.keys) h)) :
    Runs p pol q m P 54 (queue t x w top k next t.keys) := by
  intro s
  let c := address top t.keys
  have hi := (fits t sp (Nat.le_refl _)).2
  have fit := sp.fit
  have haddr : c+20 ≤ w.size := (fits t sp (Nat.le_refl _)).1
  have key : t.keys < UInt64.size := by omega
  refine At.lt (g.down.site 54) key key rfl rfl (fun yes => (Nat.lt_irrefl _ yes).elim) ?_
  intro _
  refine At.bin (g.down.site 71) (add a 10) rfl ?_
  refine At.bin (g.down.site 72) (add (a+10) t.keys) rfl ?_
  refine Indices.store (i:=a+10+t.keys) (j:=c) (g.down.site 73) w rfl rfl rfl hi (by omega) ?_
  refine At.write (g.down.site 74) 9 c.toUInt64 rfl ?_
  refine At.write (g.down.site 75) 10 t.base.toUInt64 rfl ?_
  refine At.bin (g.down.site 76) (add c 20) rfl ?_
  refine At.jump (g.down.site 77) ?_
  have full : address top t.width = c+20 := by
    have := t.positive; unfold c address Size.keys; omega
  rw [t.last,full] at more
  exact At.rebase more rfl

end Queue

end ViveProofs.Libraries.BTree.Repack
