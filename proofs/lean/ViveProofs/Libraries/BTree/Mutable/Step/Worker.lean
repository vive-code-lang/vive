-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Step.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

namespace Step

theorem initial (v : Arena) (x : Interval) (s : Paths) (b : Bool) :
    input v x s b ++ Array.replicate 22 none = packed 26 (start v x s b) := by
  refine Traversal.initialSlots (n:=4) (input v x s b) (start v x s b) rfl ?_ 22
  intro j h
  simp [start,Bank.put,Bank.set,Bank.empty,show 0≠j by omega,show 1≠j by omega]

private theorem choose (g : Layout p q) (b : Bool)
    (rev : readArg (packed 26 w) (.reg 1) = .ok (dir b))
    (at_ : readArg (packed 26 w) (.reg (if b then 17 else 16)) = .ok t)
    (next : At p pol q 26 13 m (w.put 6 t) post) : At p pol q 26 9 m w post := by
  cases b
  · refine At.zero (g.body.site 9) 0 rev (fun _ => ?_) (fun no => (no rfl).elim)
    exact At.set (g.body.site 10) t at_ (At.jump (g.body.site 11) next)
  · refine At.zero (g.body.site 9) 1 rev (fun z => (by decide : (1:UInt64) ≠ 0) z |>.elim) (fun _ => ?_)
    exact At.set (g.body.site 12) t at_ next

theorem worker (g : Layout p q) (ok : Ready v x s) (b : Bool) :
    ∃ cost out, Returns p pol cost (Machine.frame q (input v x s b)) m (useful x) (result v x s b out) m ∧
      Ready v (x.next b) out ∧ Shift.Update s out x b := by
  by_cases h : x.live
  · have live := inside (back:=b) ok.upper h
    have nz : Range.ticket v x false ≠ 0 := by rw [ticket_eq h]; simp [handle]
    obtain ⟨_,out,ran,held,shift⟩ := Shift.worker (m:=m) (pol:=pol) g.shiftJob ok h b
    let y := x.next b
    let i := x.rank b
    let slot := v.slot i
    have loc : (Range.ticket v x b).toUInt64 - 1 = slot.toUInt64 := by
      rw [ticket_eq h]
      exact dec _
    have num : x.length.toUInt64 - 1 = y.length.toUInt64 := by
      have len : x.length = y.length + 1 := by
        rw [Interval.length_next]
        unfold Interval.length Interval.live at *
        omega
      rw [len,dec]
    let vals := #[none,word (dir b),some (ticketOf v y out i),some (v.value i)]
    have full : ∃ n, Returns p pol n (Machine.frame q (input v x s b)) m true vals m := by
      apply Produces.returns
      refine Produces.start g.body (n:=26) (s:=start v x s b) ?_ (initial v x s b)
      refine Records.unpack (g.body.site 0) (fields v.object v x s) rfl ?_
      refine Records.unpack (g.body.site 1) (Replace.original v) rfl ?_
      refine Records.unpack (g.body.site 2) (pathFields v x s) rfl ?_
      refine At.set (g.body.site 3) (Range.ticket v x false).toUInt64 rfl ?_
      refine testZero (g.body.site 4) (ticket_fits ok.upper false) rfl (fun z => (nz z).elim) (fun _ => ?_)
      refine choose g b (t:=(Range.ticket v x b).toUInt64) rfl (by cases b <;> rfl) ?_
      refine At.bin (g.body.site 13) loc rfl ?_
      refine Records.pack (g.body.site 14) (Replace.original v) rfl ?_
      refine At.borrow (g.body.site 15) v.object rfl ?_
      refine Records.unpack (g.body.site 16) (Replace.original v) rfl ?_
      refine At.call g.shift (g.body.site 17) (slots v y out) ran rfl
        (restore_four rfl) ?_
      refine At.clear (g.body.site 27) 7 rfl ?_
      refine Replace.take v live (g.body.site 18) rfl rfl ?_
      refine Records.unpack (g.body.site 19) [v.key i,v.value i] rfl ?_
      refine At.set (g.body.site 20) x.length.toUInt64 rfl ?_
      refine At.bin (g.body.site 21) num rfl ?_
      refine Records.pack (g.body.site 22) (Replace.fields v (Replace.hole v i)) rfl ?_
      refine Records.pack (g.body.site 23) (pathFields v y out) rfl ?_
      refine Records.pack (g.body.site 24) (fields (Replace.pending v i) v y out) rfl ?_
      refine Records.pack (g.body.site 25) [pending v y out i,.word slot.toUInt64,v.key i] rfl ?_
      exact At.finish (g.body.site 26) vals rfl ⟨rfl,rfl,rfl⟩
    obtain ⟨cost,run_⟩ := full
    exact ⟨cost,out,by simpa [useful,h,result] using run_,held,shift⟩
  · have z : (Range.ticket v x false).toUInt64 = 0 := by simp [Range.ticket,Interval.pick,h]
    have full : ∃ n, Returns p pol n (Machine.frame q (input v x s b)) m false (input v x s b) m := by
      apply Produces.returns
      refine Produces.start g.body (n:=26) (s:=start v x s b) ?_ (initial v x s b)
      refine Records.unpack (g.body.site 0) (fields v.object v x s) rfl ?_
      refine Records.unpack (g.body.site 1) (Replace.original v) rfl ?_
      refine Records.unpack (g.body.site 2) (pathFields v x s) rfl ?_
      refine At.set (g.body.site 3) (Range.ticket v x false).toUInt64 rfl ?_
      refine At.zero (g.body.site 4) _ rfl (fun _ => ?_) (fun no => (no z).elim)
      refine Records.pack (g.body.site 5) (Replace.original v) rfl ?_
      refine Records.pack (g.body.site 6) (pathFields v x s) rfl ?_
      refine Records.pack (g.body.site 7) (fields v.object v x s) rfl ?_
      exact At.finish (g.body.site 8) (input v x s b) rfl ⟨rfl,rfl,rfl⟩
    obtain ⟨cost,run_⟩ := full
    exact ⟨cost,s,by simpa [useful,h,result] using run_,by simpa [Interval.next,h] using ok,.unchanged s⟩

end Step

end Mutable

end ViveProofs.Libraries.BTree
