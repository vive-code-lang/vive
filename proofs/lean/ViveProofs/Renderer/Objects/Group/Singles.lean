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
open Library.Bytes.Access (Probe)
variable {ctx : Scope} {s : Slots} {m : Memory} {t : C.Views.Transfer}

theorem permittedOne (h : ObjectC.Group.extra ctx y n body op) : Objects.atomic op := by
  unfold ObjectC.Group.extra at h
  split at h
  · obtain ⟨_,_,form⟩ := h
    unfold plainByte at form
    split at form <;> first | rfl | contradiction
  · rfl
  · contradiction

private theorem direct (t : C.Views.Transfer) (view : C.Objects.Machine.descriptor vars c t.view = some d)
    (idx : Workers.WordVal (C.Objects.Machine.lookup vars c) t.index x) :
    Renderer.Test (C.Objects.Machine.lookup vars c) t.toOperands.room (x.toNat < d.length.toNat) := by
  simpa only [C.Views.Transfer.Operands.room,UInt64.lt_iff_toNat_lt] using
    (Views.asWord idx).lt (Views.asWord (byteLength view))

private theorem enabled {cond : C.Scalar.Expr} {v : Bool} (h : Renderer.Test (C.Objects.Machine.lookup vs s_) cond v) :
    possible vs s_ (some cond) = some v := by
  exact Views.condition h

private theorem width (h : ObjectC.Machine.Normal k raw) :
    C.Scalar.CType.u64.convert ((C.Objects.Machine.ctype k).convert raw.toNat) = raw.toNat := by
  have t := congrArg UInt64.toNat h
  let x := (C.Objects.Machine.ctype k).convert raw.toNat
  change (x % 2^64).toNat.toUInt64.toNat = _ at t
  change x % 2^64 = _
  simp at t
  omega

theorem single (st : Match ctx base m s c) (h : ObjectC.Group.extra ctx y n body op)
    (ran : runOp policy s m op = .ok out) :
    Follows ctx base m c (ObjectC.Machine.writesSlot op) out (C.label y) (C.label n)
      (body.eval ctx.vars c m.regions base) := by
  unfold ObjectC.Group.extra at h
  split at h
  · rename_i cond t
    obtain ⟨yes,no,form⟩ := h
    unfold plainByte at form
    split at form
    · rename_i dst src idx
      obtain ⟨eq,kind,name,index,target⟩ := form
      obtain ⟨dest,addr,action⟩ := Option.map_eq_some'.mp target
      obtain ⟨v,old,more⟩ := Result.bind_ok ran
      obtain ⟨i,read,_⟩ := Result.bind_ok more
      obtain ⟨d,same,live,view⟩ := st.view old kind name
      have len : d.length.toNat = v.length := congrArg ByteView.length same
      have test_ : possible ctx.vars c cond = some (decide (i.toNat < v.length)) := by
        rw [eq,←len]
        exact enabled (direct _ view (st.arg read index))
      let x := Probe.mk policy m v i 0
      have got := Probe.load (dst := dst) x old read
      by_cases hit : i.toNat < v.length
      · have valid : x.readable := decide_eq_true hit
        rw [valid] at got
        cases Except.ok.inj (got.symm.trans ran)
        have byte_ := getByte live.resident (same.symm ▸ hit)
        rw [same] at byte_
        have idx_ := ObjectC.Machine.Eval.word (base := base) (st.arg read index)
        have write_ := st.put addr x.prior
        simp only [Probe.prior,UInt8.toNat_toUInt64,x] at write_
        refine ⟨_,?_,st.assigned addr x.prior,id,.set trivial⟩
        simp [C.Objects.Machine.Block.eval,C.Objects.Machine.access,test_,hit,view,idx_,←action,yes,byte_,write_,x,Probe.prior]
      · have valid : x.readable = false := decide_eq_false hit
        rw [valid] at got
        cases Except.ok.inj (got.symm.trans ran)
        exact ⟨_,by simp [C.Objects.Machine.Block.eval,C.Objects.Machine.access,test_,hit,no]; rfl,st,id,.same⟩
    · rename_i dst idx rhs
      obtain ⟨kind,name,editable,index,rest⟩ := form
      split at rest <;> try contradiction
      rename_i val action
      obtain ⟨source,eqn⟩ := rest
      obtain ⟨v,get,more⟩ := Result.bind_ok ran
      obtain ⟨x,read,tail⟩ := Result.bind_ok more
      obtain ⟨w,read_,_⟩ := Result.bind_ok tail
      obtain ⟨d,same,live,view⟩ := st.view get kind name
      obtain ⟨enc,valid⟩ := byteResident d live same
      have idx_ := ObjectC.Machine.Eval.word (base := base) (st.arg read index)
      have rhs_ := ObjectC.Machine.Eval.word (base := base) (st.arg read_ source)
      have len : d.length.toNat = v.length := enc.length
      have test_ : possible ctx.vars c cond = some (decide (x.toNat < v.length ∧ w ≤ 255)) := by
        rw [eqn,←len]
        have fits := (Views.asWord (st.arg read_ source)).bound
        simpa [ViewC.writeTest,ByteAccess.Parsing.small] using enabled (eval_and (direct _ view (st.arg read index)) fits)
      by_cases hit : x.toNat < v.length ∧ w ≤ 255
      · have room : x.toNat+ByteLayout.u8.bytes ≤ v.length := hit.1
        have small : w ≤ ByteLayout.u8.maxValue := hit.2
        rw [RepeatedStores.run_store_field get read read_ room small] at ran
        cases ran
        have written := Renderer.Views.Packed.store (i := x) (skip := 0) (l := .u8) enc (.inr valid) room C.Views.Packed.portable w
        have stable : Keeps ctx.alignments m (RepeatedStores.writeField v m x.toNat w .u8) := by
          apply byteKeep (Interleaving.field (word := w) v valid room)
          intro i held
          have ne : v.region ≠ i := by
            intro eq
            rw [←eq,←same] at held
            exact Bool.noConfusion (live.protectedRegion.symm.trans held)
          simp [RepeatedStores.writeField,ne]
        exact ⟨_,by simp [C.Objects.Machine.Block.eval,C.Objects.Machine.access,test_,hit,idx_,action,rhs_,view,editable,written,yes,guard],stable (_same:=rfl) st,@stable,.same⟩
      · have fail : v.length < x.toNat + ByteLayout.u8.bytes ∨ ByteLayout.u8.maxValue < w := by
          by_cases h : x.toNat < v.length
          · exact .inr (by change 255 < w; simpa using (fun ok => hit ⟨h,ok⟩ : ¬w ≤ 255))
          · exact .inl (by change v.length < x.toNat + 1; omega)
        simp [runOp,get,read,read_,fail,bind,Except.bind,pure,Except.pure] at ran
        cases ran
        exact ⟨_,by simp [C.Objects.Machine.Block.eval,C.Objects.Machine.access,test_,hit,no],st,id,.same⟩
    · contradiction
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
  · contradiction

end ViveProofs.Renderer.Objects.Group
