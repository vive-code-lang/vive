-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BinaryHeap.Push.Offer

namespace ViveProofs.Libraries.BinaryHeap.Push

open Vive.Core Reference Library IndexedSort
open Collection.Dense

theorem worker (g : Layout p q key) (s : Input key) :
    Produces p s.policy (Machine.frame q s.args) s.mem (post s) := by
  let b := (Bank.empty.set 0 (some (object s.cap s.items))).set 1 (some s.item)
  obtain ⟨_,ran⟩ := offer g s
  refine Produces.start g.body (n:=4) (s:=b) ?_ rfl
  refine Records.unpack (g.body.site 0) [.buffer s.cap s.items] rfl ?_
  refine At.write (g.body.site 1) 3 s.items.size.toUInt64 rfl ?_
  cases h : s.room.ok <;> rw [h] at ran
  · refine At.call g.push (g.body.site 2) id ran rfl (restore_keep rfl) ?_
    refine Records.pack (g.body.site 6) [.buffer s.cap s.items] rfl ?_
    exact At.finish (g.body.site 7) s.args rfl ⟨h.symm,rfl,rfl⟩
  let data := s.items.push s.item
  have count : s.items.size+1≤data.size := by simp [data]
  obtain ⟨keys,hole⟩ := appended s h
  obtain ⟨_,_,_,mem,climb,out,j,rfl,rfl,same,repair⟩ :=
    Rise.worker (pol:=s.policy) (m:=s.room.mem) g.rise keys s.room.cap (s.items.size+1)
      count (.inr (by omega)) hole
  subst mem
  refine At.call g.push (g.body.site 2) (fun t => (t.set 2 (some (.buffer s.room.cap data))).set 1 none)
    ran rfl (restore_pair rfl) ?_
  refine At.call g.climb (g.body.site 3) (fun t => (t.set 2 (some (.buffer s.room.cap out))).set 3 (reg j))
    climb rfl (restore_pair rfl) ?_
  refine Records.pack (g.body.site 4) [.buffer s.room.cap out] rfl ?_
  exact At.finish (g.body.site 5) (args s.room.cap out none) rfl ⟨h.symm,rfl,out,rfl,repair⟩

end ViveProofs.Libraries.BinaryHeap.Push
