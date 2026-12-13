-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Joining.Copy.Dispatch

/-! Repeating the intervening separator once per gap allocates
    precisely the size the nested length worker returned. -/
namespace Vive.Core.Reference.Library.Collection.Joining.Copy
variable {r : Request}

def repeated (r : Request) : Cloning.Repeat.Request :=
  ⟨⟨r.sep,r.bound,policy r,r.rows.mem⟩,(gaps r).toUInt64⟩

private theorem times : (repeated r).times = gaps r := UInt64.toNat_ofNat_of_lt' (fitsGap r)
private theorem sameSize (h : onlyGaps r) : (repeated r).total = size_ r := by
  unfold Cloning.Repeat.Request.total
  rw [times,h.2,Nat.mul_comm]
  rfl
private theorem result (h : onlyGaps r) : (repeated r).result = r.result true := by
  unfold Cloning.Repeat.Request.result Cloning.Repeat.Request.fits_
  simp only [sameSize h]
  rfl
private theorem value (h : onlyGaps r) : (repeated r).vector = r.vector true (xs r) := by
  have row : sep r = (repeated r).row := by
    change (IndexedBuffer.materialize (repeated r).data).toList = _
    rw [(repeated r).material,List.toList_toArray]
  unfold Cloning.Repeat.Request.vector Cloning.Repeat.Request.prefixValue Cloning.Repeat.Request.rows
  rw [sameSize h,times,allGaps r h.2,copies,row]
  rfl
private theorem units : (repeated r).work ≤ gaps r := by
  unfold Cloning.Repeat.Request.work
  rw [times]
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.le_refl _
    · apply (BufferRepeat.rounds_le (by decide)).mpr
      simpa using Nat.le_of_lt (Nat.lt_two_pow_self (n:=gaps r))

theorem separators (b : Reader p q) (h : onlyGaps r) :
    Returns p (policy r) (15+6*gaps r) ⟨q,7,ready r⟩ r.rows.mem (r.ok true) (out r) (mem r) := by
  let a := repeated r
  let f := (ready r).set! 8 a.out
  have pass : ([1,6,8].map fun i=>(ready r)[i]!).toArray = a.args none := by
    simp only [ready,slots,if_neg h.1]
    rfl
  have restore : restoreArgs (moveArgs (ready r) [1,6,8]) [1,6,8] (a.args a.out) = f := by
    simp only [f,ready,slots,if_neg h.1]
    rfl
  have rc : a.ok = r.ok true := congrArg Prod.fst (result h)
  have after : a.after = mem r := congrArg Prod.snd (result h)
  have publish : Returns p (policy r) 2 ⟨q,if a.ok then 8 else 13,f⟩ a.after (r.ok true) (out r) (mem r) := by
    rw [rc,after]
    cases receipt : r.ok true
    · have out_ : out r = r.args true none := by simp [out,Request.spec,Request.call,receipt]
      have no : Returns p (policy r) 1 ⟨q,13,f⟩ (mem r) false (out r) (mem r) := by
        rw [out_]
        exact ⟨_,ret (b.body.site 13),rfl⟩
      exact no.extend (by decide)
    · have dest : a.out = some (r.vector true (xs r)) := by
        unfold Cloning.Repeat.Request.out
        rw [rc,if_pos receipt,value h]
      let t := (ready r).set! 2 (some (r.vector true (xs r)))
      have move : runOp (policy r) f (mem r) (.move 8 2) = .ok ⟨true,t,mem r⟩ := by
        unfold f
        rw [dest]
        rfl
      have out_ : out r = output r := by simp [out,Request.spec,Request.call,receipt,output]
      rw [out_]
      exact ⟨t,(step (b.body.site 8) move).trans (ret (b.body.site 9)),rfl⟩
  have worker := (Cloning.Repeat.make (p:=p) b.copy_.cert.down).executes a
  have call_ := b.copy_.call (b.body.site 7) pass worker (Nat.le_refl 3) restore publish
  have bound : 12+6*a.work+1+2 ≤ 15+6*gaps r := by have := units (r:=r);unfold a;omega
  exact call_.extend bound

end Vive.Core.Reference.Library.Collection.Joining.Copy
