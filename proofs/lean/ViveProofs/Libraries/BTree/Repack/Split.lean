-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Repack.Code
import ViveProofs.Libraries.IndexedSort.Arithmetic
import ViveProofs.Libraries.Resident.Transfers
import ViveProofs.Libraries.BTree.Repack.Built

namespace ViveProofs.Libraries.BTree.Repack

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)

def address (top i : Nat) := top+20*i
def prior (a next i : Nat) := if i=0 then next else a+i

theorem advance (top i : Nat) : address top (i+1) = address top i+20 := by unfold address; omega
theorem separator (a next i : Nat) : prior a next (i+1) = a+1+i := by unfold prior; split <;> omega

def queue (t : Size a (h+1) n) (x : Source) (w : Indices) (top k next i : Nat) (s : Bank) :=
  let b := ((x.pending w (address top i) k (prior a next i) s).set 7 (reg (10^h))).set 9 (reg a)
  (((b.set 25 (reg t.keys)).set 27 (reg t.base)).set 28 (reg t.extra)).set 31 (reg i)

private theorem minimumWord (fits : a < UInt64.size) :
    (if a.toUInt64 = 20 then 2 else 5) = minimum a := by
  have eq : a.toUInt64 = 20 ↔ a = 20 := by
    rw [←UInt64.toNat_inj,UInt64.toNat_ofNat_of_lt' fits];rfl
  simp [minimum,eq]

private theorem largest (a b : Nat) : (if a<b then b else a) = max a b := by split <;> omega

theorem split (g : Layout q) (x : Source) (t : Size a (h+1) n) (sp : Space w a top n)
    (digits : 10^(h+1) < UInt64.size) (len : n < UInt64.size)
    (more : Runs p pol q m P 54 (queue t x (w.write a t.keys) top k next 0)) :
    Runs p pol q m P 11 (x.active w top k next a n (h+1)) := by
  intro s
  have hi := sp.full
  have fits := sp.fit
  have many := t.positive
  have small := t.digits
  have minFit : minimum a < UInt64.size := by unfold minimum;split <;> decide
  have ten : 1 < 10^(h+1) := by
    have : 0 < 10^h := Nat.pow_pos (by decide)
    rw [Nat.pow_succ];omega
  let d := n / 10^(h+1) + 1
  have dFit : d < UInt64.size := by
    have low : d ≤ t.width := Nat.le_max_left ..
    have := sp.base
    omega
  have keys : t.keys ≤ n := by
    have used := t.spent t.width
    rw [t.end_] at used
    unfold Size.keys;omega
  refine Resident.testEq (g.down.site 11) rfl rfl digits (show 1 < UInt64.size by decide)
    (fun eq => (Nat.ne_of_gt ten eq).elim) ?_
  intro _
  refine Resident.choose (x:=a.toUInt64) (v:=20) (i:=2) (j:=5) (g.down.site 43) rfl rfl rfl rfl ?_
  rw [minimumWord (show a < UInt64.size by omega)]
  refine divmod (g.down.site 44) len digits (by omega) rfl rfl ?_
  refine At.bin (g.down.site 45) (inc (n / 10^(h+1))) rfl ?_
  refine selectLT (u:=minimum a) (v:=d) (g.down.site 46) dFit minFit rfl rfl rfl rfl ?_
  rw [largest]
  refine At.bin (g.down.site 47) (subtract (show 1 ≤ t.width by omega)) rfl ?_
  refine Indices.store (i:=a) (j:=t.keys) (g.down.site 48) w rfl rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.down.site 49) (subtract keys) rfl ?_
  refine divmod (g.down.site 50) (show t.total < UInt64.size by unfold Size.total;omega)
    (show t.width < UInt64.size by have := sp.base;omega) (by omega) rfl rfl ?_
  refine divmod (g.down.site 51) digits (show 10 < UInt64.size by decide) (by decide) rfl rfl ?_
  rw [show 10^(h+1) / 10 = 10^h by simp [Nat.pow_succ]]
  refine At.write (g.down.site 52) 29 t.keys.toUInt64 rfl ?_
  refine At.write (g.down.site 53) 31 0 rfl ?_
  exact At.rebase more rfl

end ViveProofs.Libraries.BTree.Repack
