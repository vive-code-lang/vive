-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Examples.DurableKV.Chunks

namespace Vive.Examples.DurableKV.Loop
open Core Reference Provider Requires

private abbrev LoopRule (p : Checked) (policy : RunPolicy) (writer : NativeLeaf) (fd : Value) (v : ByteView) :=
  Rule p policy (BoundedCount writer) (invariant writer fd v)

private theorem length : LoopRule p policy w fd v 0 (.step (.len 4 2) 1 1) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨h,rfl⟩ := initial
  simp only [runOp,readLength,live h.input,bind,Except.bind,pure,Except.pure] at ran
  cases ran
  have := h.size
  exact ⟨⟨by simpa,by simpa only [other (by decide : 4 ≠ 0)] using h.descriptor,
    by simpa only [other (by decide : 4 ≠ 2)] using h.input⟩,rfl,write_at (by omega) _⟩

private theorem start : LoopRule p policy w fd v 1 (.step (.set 5 (.lit 0)) 2 2) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨h,rfl,total⟩ := initial
  cases ran
  have := h.size
  refine ⟨0,⟨⟨by simpa,?_,?_⟩,?_,?_⟩,.empty,True.intro⟩
  all_goals simp (disch := omega) only [other,write_at,h.input,h.descriptor,total] <;> rfl

private theorem testMore (max : v.length < 2^64) : LoopRule p policy w fd v 2 (.step (.cmp .lt (.reg 5) (.reg 4)) 3 12) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨k,h,done,_⟩ := initial
  have small := done.fits
  simp only [runOp,word h.copied,word h.total,IR.Cmp.eval,bind,Except.bind,pure,Except.pure] at ran
  cases ran
  simp only [decide_eq_true_eq,UInt64.lt_iff_toNat_lt,nat max,nat (Nat.lt_of_le_of_lt small max)]
  split
  · exact ⟨k,h,done,by assumption⟩
  · have : k = v.length := by omega
    subst k; exact done

private theorem remaining (max : v.length < 2^64) :
    LoopRule p policy w fd v 3 (.step (.bin .sub 7 (.reg 4) (.reg 5)) 4 4) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨k,h,done,more⟩ := initial
  change k < v.length at more
  have diff : v.length.toUInt64 - k.toUInt64 = (v.length-k).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub,nat max,nat (by omega),nat (by omega)]
    omega
  simp only [runOp,word h.copied,word h.total,IR.Bin.eval,diff,bind,Except.bind,pure,Except.pure] at ran
  cases ran
  have := h.size
  exact ⟨k,h.update 7 (by decide) _,done,more,write_at (by omega) _⟩

private theorem openTail (max : v.length < 2^64) :
    LoopRule p policy w fd v 4 (.step (.openWindow ⟨6,2,.reg 5,.reg 7,none⟩) 5 13) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨k,h,done,more,tail⟩ := initial
  have view : readByteView s 2 = .ok v := by simp [readByteView,live h.input,bind,Except.bind,pure,Except.pure]
  have select : v.window k (v.length-k) = some (suffix v k) := by
    simp [ByteView.window,suffix,show k + (v.length-k) ≤ v.length by omega,show v.length-k ≠ 0 by omega]
  obtain ⟨_,src,run⟩ := Result.bind_ok ran
  cases view.symm.trans src
  obtain ⟨_,n,run⟩ := Result.bind_ok run
  cases (word tail).symm.trans n
  obtain ⟨_,first,run⟩ := Result.bind_ok run
  change (readArg s (.reg 5) >>= fun x => pure (some x)) = _ at first
  simp only [word h.copied,bind,Except.bind,pure,Except.pure] at first
  cases first
  simp only [Option.bind,nat (n := k) (by omega),nat (n := v.length-k) (by omega),select,pure,Except.pure] at run
  cases run
  have := h.size
  exact ⟨k,h.update 6 (by decide) _,done,write_at (by omega) _⟩

private theorem clearCount : LoopRule p policy w fd v 5 (.step (.clear 8) 6 6) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨k,h,done,view⟩ := initial
  cases ran
  exact ⟨k,h.update 8 (by decide) _,done,(other (by decide : 8 ≠ 6)).trans view,write_at h.size none⟩

private theorem write (provider : Binding p raw w) :
    LoopRule p policy w fd v 6 (.step (.call raw [] [0,1,6,8,3] []) 15 16) := by
  refine .call ?_
  intro s log child status slots replies current found returned good
  cases status
  · trivial
  obtain ⟨k,h,done,view,_⟩ := current
  obtain ⟨rfl,same⟩ := provider.reply found returned
  let xs := [0,1,6,8,3]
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
    refine ⟨⟨by simpa only [frame,SlotTransfer.restored_size] using size,?_,?_⟩,?_,?_⟩
    · exact (SlotTransfer.restored_value s slots xs (i := 0) (j := 0) ⟨rfl,by simp [xs]⟩ (by omega)).trans (same.trans descriptor)
    · exact (SlotTransfer.restored_other s slots xs (i := 2) (by simp [xs])).trans h.input
    · exact (SlotTransfer.restored_other s slots xs (i := 4) (by simp [xs])).trans h.total
    · exact (SlotTransfer.restored_other s slots xs (i := 5) (by simp [xs])).trans h.copied
  have nval : frame[8]! = some (.word n) :=
    (SlotTransfer.restored_value s slots xs (i := 8) (j := 3) ⟨rfl,by simp [xs]⟩ size).trans result
  exact ⟨k,n,saved,nval,total,by simp,fun positive => .next done rfl rfl descriptor window result positive total⟩

private theorem testCount : LoopRule p policy w fd v 7 (.step (.cmp .eq (.reg 8) (.lit 0)) 8 10) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨k,n,h,result,fits,_,done⟩ := initial
  rw [runOp,word result] at ran
  simp only [readArg,IR.Cmp.eval,bind,Except.bind,pure,Except.pure] at ran
  cases ran
  split
  · trivial
  rename_i nonzero
  have more : 0 < n.toNat := by
    have pos : n ≠ 0 := by simpa using nonzero
    have diff : n.toNat ≠ (0:UInt64).toNat := fun equal => pos (UInt64.toNat_inj.mp equal)
    simp at diff
    omega
  exact ⟨k,n,h,result,fits,fun _ => more,done⟩

private theorem add (max : v.length < 2^64) : LoopRule p policy w fd v 10 (.step (.bin .add 5 (.reg 5) (.reg 8)) 11 11) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨k,n,h,result,fits,progress,done⟩ := initial
  have fitsWord : k.toUInt64+n = (k+n.toNat).toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add,nat (by omega),nat (by omega)]
    omega
  simp only [runOp,word h.copied,word result,IR.Bin.eval,fitsWord,bind,Except.bind,pure,Except.pure] at ran
  cases ran
  have := h.size
  refine ⟨_,⟨⟨by simpa,?_,?_⟩,?_,?_⟩,done (progress rfl),True.intro⟩
  all_goals simp (disch := omega) only [other,write_at,h.descriptor,h.input,h.total]

private theorem endView : LoopRule p policy w fd v 15 (.step (.endLoans [6]) 7 7) := by
  refine .op rfl ?_
  intro s log m out initial ran
  obtain ⟨k,n,h,result,fits,pos,done⟩ := initial
  cases ran
  exact ⟨k,n,h.update 6 (by decide) _,(other (by decide : 6 ≠ 8)).trans result,fits,pos,done⟩

theorem rules (provider : Binding p raw w) (max : v.length < 2^64) :
    Rules p policy (BoundedCount w) (invariant w fd v) 0 (writeLoop raw) := by
  refine ⟨length,start,testMore max,remaining max,openTail max,clearCount,write provider,testCount,?_,.ret,
    add max,.jump (fun _ _ h => h),.ret,?_,.ret,endView,?_,trivial⟩
  all_goals exact .op rfl (by intros; split <;> trivial)

/-- Every successful return consumed the complete original view, even
    if the host reports a sequence of short writes. -/
theorem complete (provider : Binding p raw w) (loop : Body p name (writeLoop raw) 5)
    (found : p.findProc? name = some q) (call : Returned p policy q args true out log)
    (reports : ∀ r ∈ log, BoundedCount w r) (size : args.size = 4)
    (file : args[0]! = some fd) (bytes : args[2]! = some (.byteView view)) (fits : view.length < 2^64) :
    Chunks w fd view view.length log := by
  have initial : invariant w fd view 0 (entrySlots loop.proc args) [] := by
    have space := loop.space
    exact ⟨⟨by simp [entrySlots,size]; omega,(entrySlots_value (by omega)).trans file,
      (entrySlots_value (by omega)).trans bytes⟩,rfl⟩
  exact loop.apply found call reports (rules provider fits) initial (pc := 12) rfl

end Vive.Examples.DurableKV.Loop
