-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Examples.DurableKV.Chunks

namespace Vive.Examples.DurableKV.Loop
open Core Reference Provider Requires

private abbrev LoopRule (p : Checked) (policy : RunPolicy) (writer : NativeLeaf) (fd : Value) (v : ByteView) :=
  Rule p policy (BoundedCount writer) (invariant writer fd v)

private theorem start : LoopRule p policy w fd v 0 (.step (.set 4 (.lit 0)) 1 1) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨h,rfl⟩ := initial
  cases ran
  exact ⟨0,h.advance 0,.empty,True.intro⟩

private theorem length (h : Cursor fd v s k) (aux : 5 ≤ dst) (fits : dst < s.size)
    (ran : runOp policy s m (.len dst 2) = .ok out) :
    Cursor fd v out.slots k ∧ out.slots[dst]! = some (.word v.length.toUInt64) := by
  simp only [runOp,readLength,live h.input,bind,Except.bind,pure,Except.pure] at ran
  cases ran
  exact ⟨h.update dst aux _, write_at fits _⟩

private theorem testMore (max : v.length < 2^64) : LoopRule p policy w fd v 2 (.step (.cmp .lt (.reg 4) (.reg 5)) 3 15) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨k,h,done,total⟩ := initial
  have small := done.fits
  simp only [runOp,word h.copied,word total,IR.Cmp.eval,bind,Except.bind,pure,Except.pure] at ran
  cases ran
  simp only [decide_eq_true_eq,UInt64.lt_iff_toNat_lt,nat max,nat (Nat.lt_of_le_of_lt small max)]
  split
  · exact ⟨k,h,done,by assumption⟩
  · have : k = v.length := by omega
    subst k; exact done

private theorem remaining :
    LoopRule p policy w fd v 5 (.step (.bin .sub 7 (.reg 6) (.reg 4)) 6 6) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨k,h,done,more,total⟩ := initial
  have diff : v.length.toUInt64 - k.toUInt64 = (v.length-k).toUInt64 := (UInt64.ofNat_sub done.fits).symm
  simp only [runOp,word h.copied,word total,IR.Bin.eval,diff,bind,Except.bind,pure,Except.pure] at ran
  cases ran
  have := h.size
  exact ⟨k,h.update 7 (by decide) _,done,more,write_at (by omega) _⟩

private theorem openTail (max : v.length < 2^64) :
    LoopRule p policy w fd v 6 (.step (.openWindow ⟨8,2,.reg 4,.reg 7,none⟩) 7 16) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨k,h,done,more,tail⟩ := initial
  have select : v.window k (v.length-k) = some (suffix v k) := by
    simp [ByteView.window,suffix,show k + (v.length-k) ≤ v.length by omega,show v.length-k ≠ 0 by omega]
  simp only [runOp,readByteView,live h.input,readWindowStart,word tail,word h.copied,
    bind,Except.bind,pure,Except.pure,Option.bind,nat (n := k) (by omega),nat (n := v.length-k) (by omega),select] at ran
  cases ran
  have := h.size
  exact ⟨k,h.update 8 (by decide) _,done,write_at (by omega) _⟩

private theorem write (provider : Binding p raw w) :
    LoopRule p policy w fd v 8 (.step (.call raw [] [0,1,8,9,3] []) 18 19) := by
  refine .call ?_
  intro s log child status slots replies current found returned good
  cases status
  · trivial
  obtain ⟨k,h,done,view⟩ := current
  obtain ⟨rfl,same⟩ := provider.reply found returned
  let xs := [0,1,8,9,3]
  let actual := gatherArgs s xs
  let reply : Reply := ⟨w,actual,true,slots⟩
  have descriptor : actual[0]! = some fd := (gatherArgs_value s xs rfl).trans h.descriptor
  have window : actual[2]! = some (.byteView (suffix v k)) := (gatherArgs_value s xs rfl).trans view
  obtain ⟨n,result,fits⟩ := good reply (by simp [reply,actual,xs]) rfl rfl _ window
  have bounds := done.fits
  have total : k+n.toNat ≤ v.length := by unfold suffix at fits; simp only at fits; omega
  have size := h.size
  let frame := SlotTransfer.restored s xs slots
  have saved : Cursor fd v frame k := by
    refine ⟨⟨by simpa only [frame,SlotTransfer.restored_size] using size,?_,?_⟩,?_⟩
    · exact (SlotTransfer.restored_value s slots xs (i := 0) (j := 0) ⟨rfl,by simp [xs]⟩ (by omega)).trans (same.trans descriptor)
    · exact (SlotTransfer.restored_other s slots xs (i := 2) (by simp [xs])).trans h.input
    · exact (SlotTransfer.restored_other s slots xs (i := 4) (by simp [xs])).trans h.copied
  have nval : frame[9]! = some (.word n) :=
    (SlotTransfer.restored_value s slots xs (i := 9) (j := 3) ⟨rfl,by simp [xs]⟩ size).trans result
  refine ⟨k,n,saved,nval,fun nonzero => .next done rfl rfl descriptor window result ?_ total⟩
  exact Nat.pos_of_ne_zero (by simpa [← UInt64.toNat_inj] using nonzero)

private theorem testCount : LoopRule p policy w fd v 10 (.step (.cmp .eq (.reg 9) (.lit 0)) 11 13) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨k,n,h,result,done⟩ := initial
  rw [runOp,word result] at ran
  simp only [readArg,IR.Cmp.eval,bind,Except.bind,pure,Except.pure] at ran
  cases ran
  split
  · trivial
  · rename_i nonzero
    exact ⟨k,n,h,result,fun _ => done (by simpa using nonzero)⟩

private theorem add : LoopRule p policy w fd v 13 (.step (.bin .add 4 (.reg 4) (.reg 9)) 14 14) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨k,n,h,result,done⟩ := initial
  have fitsWord : k.toUInt64+n = (k+n.toNat).toUInt64 := by simp [Nat.toUInt64]
  simp only [runOp,word h.copied,word result,IR.Bin.eval,fitsWord,bind,Except.bind,pure,Except.pure] at ran
  cases ran
  exact ⟨_,h.toHeader.advance _,done True.intro,True.intro⟩

private theorem endView : LoopRule p policy w fd v 18 (.step (.endLoans [8]) 10 10) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨k,n,h,result,done⟩ := initial
  cases ran
  exact ⟨k,n,h.update 8 (by decide) _,(other (by decide : 8 ≠ 9)).trans result,done⟩

theorem rules (provider : Binding p raw w) (max : v.length < 2^64) :
    Rules p policy (BoundedCount w) (invariant w fd v) 0 (writeLoop raw) := by
  refine ⟨start,.op rfl ?_,testMore max,.op rfl ?_,.op rfl ?_,remaining,openTail max,.op rfl ?_,
    write provider,.ret,testCount,?_,.ret,add,.jump (fun _ _ h => h),.ret,?_,.ret,endView,?_,trivial⟩
  · intro s log m out ⟨k,h,done,_⟩ ran
    rw [ite_self]
    obtain ⟨saved,n⟩ := length h (by decide) (by have := h.size; omega) ran
    exact ⟨k,saved,done,n⟩
  · intro s log m out ⟨k,h,done,more⟩ ran
    rw [ite_self]
    obtain ⟨saved,n⟩ := length h (by decide) (by have := h.size; omega) ran
    exact ⟨k,saved,done,more,n⟩
  · intro s log m out ⟨k,h,done,more,n⟩ ran
    simp only [runOp,word h.copied,word n,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    split
    · exact ⟨k,h,done,more,n⟩
    · trivial
  · intro s log m out ⟨k,h,done,view⟩ ran
    cases ran
    exact ⟨k,h.update 9 (by decide) _,done,(other (by decide : 9 ≠ 8)).trans view⟩
  all_goals exact .op rfl (by intros; split <;> trivial)

/-- Every successful return consumed the complete original view, even
    if the host reports a sequence of short writes. -/
theorem complete (provider : Binding p raw w) (loop : WriteBody p name raw)
    (found : p.findProc? name = some q) (call : Returned p policy q args true out log)
    (reports : ∀ r ∈ log, BoundedCount w r) (size : args.size = 4)
    (file : args[0]! = some fd) (bytes : args[2]! = some (.byteView view)) (fits : view.length < 2^64) :
    Chunks w fd view view.length log := by
  have initial : invariant w fd view 0 (entrySlots loop.proc args) [] := by
    have space := loop.space
    exact ⟨⟨by simp [entrySlots,size]; omega,(entrySlots_value (by omega)).trans file,
      (entrySlots_value (by omega)).trans bytes⟩,rfl⟩
  exact loop.apply found call reports (rules provider fits) initial (pc := 15) rfl

end Vive.Examples.DurableKV.Loop
