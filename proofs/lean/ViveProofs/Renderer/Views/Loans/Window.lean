-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Group.Projection

/-! A local byte window uses the same descriptor projection as a
    call argument. It can only grant writes inside the parent's range. -/
namespace ViveProofs.Renderer.Views.Loans
open Vive Vive.Core Reference Native
open C.Views (Vars Block)
variable {vars : Vars} {m : Memory} {s : Slots} {c : C.Views.Slots}

private theorem rights (get : C.Views.readView c j = some parent)
    (allowed : ViewC.Group.editable vars i → ViewC.Group.editable vars j)
    (sub : Group.Within (contains d) (contains parent)) :
    Effects vars c (c.set! i (some (.view d))) m m := by
  refine ⟨.refl,?_⟩
  rintro r n ⟨k,u,ty,held,hit⟩
  by_cases eq : i=k
  · subst k
    have inside : i < c.size := by simpa using (Array.getElem?_eq_some_iff.mp held).1
    simp [inside] at held
    subst u
    refine ⟨j,parent,allowed ty,?_,sub _ _ hit⟩
    unfold C.Views.readView at get
    split at get <;> cases get
    assumption
  · exact ⟨k,u,ty,by simpa [eq] using held,hit⟩

theorem whole (h : Storage vars.length m s c homes)
    (ok : ViewC.Group.descriptorLoan vars dst src b) (full : b.bounds? = none)
    (read : readByteView s src = .ok v) :
    Follows (.window b (C.label y) label) vars m c y n ⟨true,s.set! dst (some (.byteView v)),m⟩ homes := by
  obtain ⟨write,kind,which,allowed⟩ := ok
  obtain ⟨d,seen,enc,backed⟩ := h.view read
  obtain ⟨_,slot,_⟩ := Option.map_eq_some.mp kind
  refine ⟨_,?_,h.updated (List.getElem?_eq_some_iff.mp slot).1 (.view enc backed),rights seen allowed (fun _ _ hit => hit)⟩
  simp [Block.eval,C.Views.Call.ByteWindow.child?,C.Views.getView,full,which,seen,write]

theorem openWindow (h : Storage vars.length m s c homes) [Named homes vars]
    (rule : ViewC.Group.windowLoan vars w b) (ran : runOp policy s m (.openWindow w) = .ok out) :
    Follows (.window b (C.label y) (C.label n)) vars m c y n out homes := by
  obtain ⟨dst,src,at_,num,series⟩ := w
  obtain ⟨single,⟨write,kind,which,allowed⟩,picked⟩ := rule
  cases bounds : b.bounds? <;> simp only [bounds,Option.any_none,Option.any_some,Bool.false_eq_true] at picked
  obtain ⟨start,count⟩ := of_decide_eq_true picked
  cases series <;> try contradiction
  obtain ⟨v,base,more⟩ := Result.bind_ok ran
  obtain ⟨k,len,more⟩ := Result.bind_ok more
  obtain ⟨_,loc,more⟩ := Result.bind_ok more
  obtain ⟨i,off,last⟩ := Result.bind_ok loc
  cases last
  obtain ⟨d,get,_,enc,live⟩ := h.binding base which
  have size := integer (h.arg len count)
  have offset := integer (h.arg off start)
  have fits : (¬k>d.len ∧ ¬i>d.len-k) ↔ i.toNat+k.toNat≤v.length := by
    simp only [gt_iff_lt,UInt64.lt_iff_toNat_lt,Nat.not_lt]
    by_cases ok : k.toNat ≤ d.len.toNat
    · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr ok),enc.length]; omega
    · rw [enc.length] at ok ⊢; omega
  by_cases inside : i.toNat+k.toNat≤v.length
  · obtain ⟨a,l⟩ := fits.mpr inside
    obtain ⟨child,made,holds,sub⟩ := Group.projected_view enc live inside
    have taken : v.window i.toNat k.toNat = some (Group.projected v i k) := by
      simp [ByteView.window,Group.projected,Nat.not_lt.mpr inside]
    simp only [Option.bind,taken,pure,Except.pure,Except.ok.injEq] at more
    cases more
    obtain ⟨_,slot,_⟩ := Option.map_eq_some.mp kind
    have bound := (List.getElem?_eq_some_iff.mp slot).1
    have seen : C.Views.readView c src = some d := by simpa [C.Views.getView,which] using get
    refine ⟨_,?_,h.updated bound holds,rights seen allowed sub⟩
    simp [Block.eval,C.Views.Call.ByteWindow.child?,bounds,get,size,offset,a,l,made,write]
  · have rejected : v.window i.toNat k.toNat = none := by simp [ByteView.window,Nat.lt_of_not_ge inside]
    simp only [Option.bind,rejected,pure,Except.pure,Except.ok.injEq] at more
    cases more
    refine ⟨c,?_,h,.refl⟩
    by_cases large : k>d.len
    · simp [Block.eval,C.Views.Call.ByteWindow.child?,bounds,get,size,large]
    · have outside : i>d.len-k := Classical.byContradiction fun small => inside (fits.mp ⟨large,small⟩)
      simp [Block.eval,C.Views.Call.ByteWindow.child?,bounds,get,size,offset,large,outside]

end ViveProofs.Renderer.Views.Loans
