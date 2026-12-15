-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Divide.Bulk.Bank

namespace ViveProofs.Libraries.BTree.Divide.Bulk

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {v : Arena} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory} {P : Post}

private theorem move {pair : Value} (site : q.code[pc]?=some (.step (.smove 41 (.reg 23) 33 (.reg 22)) y z))
    (src : readIndexed (packed 49 s) 41=.ok (a,xs)) (dst : readIndexed (packed 49 s) 33=.ok (b,ys))
    (at_ : readArg (packed 49 s) (.reg 23)=.ok i.toUInt64) (put : readArg (packed 49 s) (.reg 22)=.ok j.toUInt64)
    (one : i<UInt64.size) (two : j<UInt64.size) (hit : xs[i]?=some (some pair)) (slot : ys[j]?=some none)
    (more : At p pol q 49 y m ((s.set 41 (some (.indexed (a-1) (xs.set! i none)))).set 33
       (some (.indexed (b+1) (ys.set! j (some pair))))) P) : At p pol q 49 pc m s P := by
  refine At.advance site (ok:=true) ?_ more
  simp [runOp,src,dst,at_,put,UInt64.toNat_ofNat_of_lt' one,UInt64.toNat_ofNat_of_lt' two,hit,slot,
    bind,pure,Except.bind,Except.pure,packed_set,-Array.set!_eq_setIfInBounds]

theorem send (g : Layout p q) (x : Entry.Needle v) (linked : Linked x links) (room : v.cells.size≤v.links.size)
    (buf : Buffer (moving x) small) (stage : (moving x).Transit small (i+1) src dst l)
    (next : ∀ a b z, (moving x).Transit small i a b z → Runs p pol q m P 20 (sending x links w z top i a b)) :
    Runs p pol q m P 21 (sending x links w l top (i+1) src dst) := by
  let side_ := moving x
  let j := side_.slot i
  have low : i<side_.n := Nat.lt_of_succ_le stage.low
  have at_ : j<links.size := by rw [linked.size];exact Nat.lt_of_lt_of_le (side_.inside low) room
  have fill : i<l.size := Nat.lt_of_lt_of_le low (by rw [stage.save.size];exact Nat.le_trans side_.limit buf.links)
  have one : i<UInt64.size := Nat.lt_trans low side_.fit
  have two : j<UInt64.size := v.slot_fit (side_.live low)
  have last : (side_.prev (i+1)).toUInt64 - 1=j.toUInt64 := by rw [side_.prev_next];simp [j]
  have after := next _ _ _ (stage.transfer buf)
  intro s
  refine At.bin (g.body.site 21) (show (i+1).toUInt64-1=i.toUInt64 by simp) rfl ?_
  refine At.bin (g.body.site 22) last rfl ?_
  refine At.borrow (g.body.site 23) (.owner links.id_ links.table) rfl ?_
  refine load links (g.body.site 24) at_ two (linked.moving_ _ low) rfl rfl ?_
  refine Resident.dropRef (g.body.site 25) (.owner links.id_ links.table) rfl ?_
  refine Indices.store (j:=j) (g.body.site 26) l rfl rfl rfl fill one ?_
  refine move (a:=v.n-(side_.n-(i+1))) (b:=side_.n-(i+1)) (g.body.site 27) rfl rfl rfl rfl
    two one (stage.src.item low) stage.open_ ?_
  refine At.set (g.body.site 28) i.toUInt64 rfl (At.jump (g.body.site 29) ?_)
  rw [show v.n-(side_.n-(i+1))-1=v.n-(side_.n-i) by omega,show side_.n-(i+1)+1=side_.n-i by omega]
  exact At.rebase after rfl

end ViveProofs.Libraries.BTree.Divide.Bulk
