-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Singles
import ViveProofs.Renderer.Objects.Active
import ViveProofs.Renderer.Objects.Group.Packed
import ViveProofs.Renderer.Objects.Byte

namespace ViveProofs.Renderer.Objects.Group
open Vive Vive.Core Reference Native ObjectC.Group
open ObjectC.Machine (Scope Match Keeps Follows Live)
open C.Objects.Machine (ptr possible)
open Renderer.Views (integer)
variable {ctx : Scope} {s : Slots} {m : Memory} {t : C.Views.Transfer}

theorem supported (pass : permitted a ctx pc body y n op) : Views.atom op := by
  obtain ⟨_,_,h,_⟩ := pass
  unfold ObjectC.Group.extra at h
  split at h
  · rfl
  · rfl
  · have form := h.2.2.2
    unfold field at form
    split at form <;> first | rfl | contradiction
  · rfl
  · rfl
  · contradiction

private theorem direct (t : C.Views.Transfer) (view : C.Objects.Machine.descriptor vars c t.view = some d)
    (idx : Workers.WordVal (C.Objects.Machine.lookup vars c) t.index x) :
    Renderer.Test (C.Objects.Machine.lookup vars c) t.toOperands.room (x.toNat < d.length.toNat) := by
  simpa only [C.Views.Transfer.Operands.room,UInt64.lt_iff_toNat_lt] using
    (Views.asWord idx).lt (Views.asWord (byteLength view))

private theorem width (h : ObjectC.Machine.Normal k raw) :
    C.Scalar.CType.u64.convert ((C.Objects.Machine.ctype k).convert raw.toNat) = raw.toNat := by
  have t := congrArg UInt64.toNat h
  let x := (C.Objects.Machine.ctype k).convert raw.toNat
  change (x % 2^64).toNat.toUInt64.toNat = _ at t
  change x % 2^64 = _
  simp at t
  omega

theorem single (st : Match ctx base m s c) (h : ObjectC.Group.extra bounds size ctx y n body op)
    (pos : bounds = false → Views.Positioned s op) (range_ : size = false → Views.Narrow s op)
    (ran : runOp policy s m op = .ok out) :
    Follows ctx base m c (ObjectC.Machine.writesSlot op) out (C.label y) (C.label n)
      (body.eval ctx.vars c m.regions base) := by
  unfold ObjectC.Group.extra at h
  split at h
  · obtain ⟨no,body_,eq⟩ := h
    apply byteLoad st body_ ran no
    obtain ⟨_,kind,name,index,_⟩ := body_
    intro v i old read
    obtain ⟨d,same,_,view⟩ := st.view old kind name
    have len : d.length.toNat = v.length := congrArg ByteView.length same
    rw [eq,←len]
    exact Views.testedRead (direct _ view (st.arg read index))
      (fun skip => len.symm ▸ pos skip (width := 1) rfl old read)
  · rename_i cond t dst idx rhs
    obtain ⟨yes,no,kind,name,editable,index,rest⟩ := h
    split at rest <;> try contradiction
    rename_i val action
    obtain ⟨source,eqn⟩ := rest
    obtain ⟨v,x,w,get,read,read_,_⟩ := RepeatedStores.store_frame ran
    obtain ⟨d,same,live,view⟩ := st.view get kind name
    obtain ⟨enc,valid⟩ := byteResident d live same
    have idx_ := ObjectC.Machine.Eval.word (base := base) (st.arg read index)
    have rhs_ := ObjectC.Machine.Eval.word (base := base) (st.wordArg read_ source)
    have len : d.length.toNat = v.length := enc.length
    have test_ : possible ctx.vars c cond = some (decide (x.toNat < v.length ∧ w ≤ 255)) := by
      rw [eqn,←len]
      exact Views.testedWrite (direct _ view (st.arg read index)) (st.wordArg read_ source)
        (fun skip => len.symm ▸ pos skip (width := 1) rfl get read) (fun skip => range_ skip read_)
    by_cases hit : x.toNat < v.length ∧ w ≤ 255
    · have room : x.toNat+ByteLayout.u8.bytes ≤ v.length := hit.1
      have small : w ≤ ByteLayout.u8.maxValue := hit.2
      rw [RepeatedStores.run_store_field get read read_ room small enc.external] at ran
      cases ran
      have written := Renderer.Views.Packed.store (i := x) (skip := 0) (l := .u8) enc (.inr valid) room C.Views.Packed.portable w
      have stable : Keeps ctx.alignments m (RepeatedStores.writeField v m x.toNat w .u8) := by
        exact fun {_ _ _ _ eq} => keepsWrite live same room (_same := eq)
      exact ⟨_,by simp [C.Objects.Machine.Block.eval,C.Objects.Machine.access,test_,hit,idx_,action,rhs_,view,editable,written,yes,guard],stable (_same:=rfl) st,@stable,.same⟩
    · have bad : ¬(x.toNat + ByteLayout.u8.bytes ≤ v.length ∧ w ≤ ByteLayout.u8.maxValue ∧ v.external) :=
        fun fit => hit ⟨fit.1,fit.2.1⟩
      rw [RepeatedStores.refused_field get read read_ bad] at ran
      cases ran
      have fail := byteReject no (test_.trans (by simp [hit]))
      exact ⟨_,by simp [C.Objects.Machine.Block.eval,C.Objects.Machine.access,test_,hit,fail],st,id,.same⟩
  · exact transferField st h pos range_ ran
  · rename_i p ty src label_ dst i
    obtain ⟨rfl,target,kind,home,rfl⟩ := h
    simp only [runOp,scalarResult] at ran
    cases read : readArg s (.reg i) with
    | error _ => simp [read,bind,Except.bind] at ran
    | ok x =>
      simp [read,bind,Except.bind,pure,Except.pure] at ran
      cases ran
      obtain ⟨v,live,got⟩ := Result.bind_ok read
      cases v <;> cases got
      obtain ⟨raw,item,norm,ev⟩ := st.number live kind home
      cases item
      unfold ObjectC.Machine.Eval at ev
      have cast := width norm
      have done_ : (C.Scalar.Expr.cast .u64 (.load (.outer src))).eval (C.Objects.Machine.lookup ctx.vars c) =
          some ⟨.u64,x.toNat⟩ := by rw [C.Scalar.Expr.eval,ev]; simp [C.Scalar.converted,cast]
      exact ⟨_,by simp [C.Objects.Machine.Block.eval,done_,st.put target x],
        st.assigned target x,id,.set trivial⟩
  · rename_i p src label_ dst precision i
    obtain ⟨target,kind,home,rfl⟩ := h
    obtain ⟨_,result,ok⟩ := Result.bind_ok ran
    obtain ⟨bits,read,done⟩ := Result.bind_ok result
    obtain ⟨v,live,got⟩ := Result.bind_ok read
    cases v <;> try contradiction
    rename_i q x
    by_cases eq : q = precision <;> simp [readFloat,live,eq,bind,Except.bind,pure,Except.pure] at read
    subst q
    cases read
    cases done
    cases ok
    unfold Scope.scalar at kind
    split at kind <;> try contradiction
    obtain ⟨raw,item,norm,ev⟩ := st.number live kind home
    cases item
    unfold ObjectC.Machine.Eval at ev
    obtain ⟨addr,shape⟩ := Scope.access target
    have type_ := Scope.typeAt shape addr
    change _ = some C.Scalar.CType.u64 at type_
    refine ⟨_,?_,st.assigned target _,id,.set trivial⟩
    simp only [C.Objects.Machine.Block.eval, ev, C.Objects.Machine.put, type_, C.Objects.Machine.converted,
      bind, Option.bind, pure, if_true, width norm, ObjectC.Machine.word_cast, st.set addr]
  · contradiction

end ViveProofs.Renderer.Objects.Group
