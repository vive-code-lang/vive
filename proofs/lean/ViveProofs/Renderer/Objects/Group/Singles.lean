-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Singles
import ViveProofs.Renderer.Views.Control
import ViveProofs.Renderer.Objects.Group.Packed
import ViveProofs.Renderer.Objects.Argument
import ViveProofs.Renderer.Floating.Operands
import ViveProofs.Arithmetic.Floating.Machine

namespace ViveProofs.Renderer.Objects.Group
open Vive Vive.Core Reference Native ObjectC.Group
open ObjectC.Machine (Scope Match Keeps Follows Live)
open C.Objects.Machine (ptr possible Block)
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
  · unfold ObjectC.Group.scalarBits at h
    split at h <;> first | rfl | contradiction

variable {x : UInt64}

private theorem guardBits (value : Renderer.Eval (state.lookup addr) e .u64 x.toNat) :
    (C.Scalar.Action.branch (FloatingC.overflow e) no).exec addr k state =
      if x.toNat < 2^32 then k state else some ⟨no,state.store⟩ := by
  have redir := Floating.redirect_import (no := no) value
  obtain ⟨t,eval,eq⟩ := Option.bind_eq_some.mp redir
  change (FloatingC.overflow e).eval _ = some _ at eval
  by_cases legal : x.toNat < 2^32 <;> simp [legal] at eq
  all_goals simp [C.Scalar.Action.exec,eval,legal,eq]

private theorem rawShape (shape : ctx.scalar i (.fp prec)) :
    ∃ k, ctx.cell k i ∧ C.Objects.Machine.ctype k = C.Floating.carrier prec := by
  cases prec <;> exact ⟨_,shape,rfl⟩

private theorem rawLoad (st : Match ctx base m s c) (shape : ctx.scalar i (.fp prec))
    (home : ctx.home i = some p) (read : readFloat s prec i = .ok bits) :
    Renderer.Eval (C.Objects.Machine.lookup ctx.vars c) (.load (.outer p)) (C.Floating.carrier prec) bits.toNat := by
  have live : liveAt s i = .ok (.fp prec bits) := by
    have cell := (Arithmetic.Floating.read_float_iff ..).mp read
    unfold Arithmetic.Floating.FloatAt at cell
    simp [liveAt,cell]
  obtain ⟨_,kind,ty⟩ := rawShape shape
  obtain ⟨_,item,_,ev⟩ := st.number live kind home
  cases item
  rw [ty,Arithmetic.Floating.word_exact,convert_id (Floating.fits_carrier prec bits.isLt)] at ev
  exact ev

private theorem rawStore (st : Match ctx base m s c) (shape : ctx.scalar d (.fp prec))
    (home : ctx.home d = some p) (bits : IEEE.Raw prec) :
    let vals := c.set! d (some (.number bits.toNat.toUInt64))
    C.Objects.Machine.put ctx.vars c p bits.toNat = some vals ∧
      Match ctx base m (s.set! d (some (.fp prec bits))) vals := by
  obtain ⟨k,kind,ty⟩ := rawShape shape
  have eq : intWord ((C.Objects.Machine.ctype k).convert bits.toNat) = bits.toNat.toUInt64 := by
    rw [ty,convert_id (Floating.fits_carrier prec bits.isLt)]
    simpa only [Arithmetic.Floating.word_exact] using intWord_nat bits.toNat.toUInt64
  constructor
  · simp [C.Objects.Machine.put,Scope.typeAt kind home,C.Objects.Machine.converted,eq,st.set home]
  · apply st.updated (Scope.bound home)
    rw [kind.1]
    exact .number .fp (by simpa only [ObjectC.Machine.Normal,Arithmetic.Floating.word_exact] using eq)

private theorem imported (st : Match ctx base m s c) (shape : ctx.scalar d (.fp prec))
    (home : ctx.home d = some p) (fits : x.toNat < 2^prec.width) :
    C.Objects.Machine.put ctx.vars c p x.toNat = some (c.set! d (some (.number x))) ∧
      Match ctx base m (s.set! d (some (.fp prec (BitVec.ofNat prec.width x.toNat)))) (c.set! d (some (.number x))) := by
  simpa [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] using rawStore st shape home (BitVec.ofNat prec.width x.toNat)

private theorem checkedBits (earg : Renderer.Eval ((C.Scalar.State.enter [] store).lookup addr) e .u64 x.toNat)
    (target : Writable store addr p ⟨false,.u32⟩) :
    (C.Scalar.Fragment.mk [] [.branch (FloatingC.overflow e) no, .assign (.outer p) e] yes).exec addr store =
      some (if x.toNat < 2^IEEE.Precision.binary32.width then ⟨yes,written store addr p ⟨false,.u32⟩ x.toNat⟩ else ⟨no,store⟩) := by
  rw [show IEEE.Precision.binary32.width = 32 from rfl]
  simp only [C.Scalar.Fragment.exec_specified,execute_cons,guardBits earg]
  split
  · rename_i hit
    have fit := Floating.fits_carrier .binary32 hit
    change Arithmetic.InRange ⟨false,.u32⟩ x.toNat at fit
    have saved := write_outer (s:=C.Scalar.State.enter [] store) target fit
    unfold Renderer.Eval at earg
    simp only [C.Scalar.Action.exec,earg,bind,Option.bind,saved,execute_nil]
    rfl
  · rfl

private theorem singleBits (st : Match ctx base m s c) (matched : ObjectC.Group.scalarBits ctx y n op = some body)
    (ran : runOp policy s m op = .ok out) :
    Follows ctx base m c (ObjectC.Machine.writesSlot op) out (C.label y) (C.label n)
      (body.eval ctx.vars c m.regions base) := by
  unfold ObjectC.Group.scalarBits at matched
  split at matched <;> try contradiction
  all_goals
    obtain ⟨_,kind,places⟩ := Option.bind_eq_some.mp matched
    obtain ⟨p,target,places⟩ := Option.bind_eq_some.mp places
    obtain ⟨src,home,form⟩ := Option.bind_eq_some.mp places
    simp [guard] at kind
    obtain ⟨_,result,ok⟩ := Result.bind_ok ran
    obtain ⟨x,read,done⟩ := Result.bind_ok result
  · cases form; cases done; cases ok
    obtain ⟨v,live,got⟩ := Result.bind_ok read
    cases v <;> cases got
    obtain ⟨raw,item,norm,ev⟩ := st.number live kind home
    cases item
    have done_ : Renderer.Eval _ (.cast .u64 (.load (.outer src))) .u64 x.toNat :=
      cast_bits ev (Eq.trans norm (intWord_nat x).symm) (word_range x)
    unfold Renderer.Eval at done_
    exact ⟨_,by simp [C.Objects.Machine.Block.eval,done_,st.put target x],
      st.assigned target x,id,.set trivial⟩
  · cases form; cases done; cases ok
    have ev := rawLoad st kind home read
    have put_ := st.put target x.toNat.toUInt64
    rw [Arithmetic.Floating.word_exact] at put_
    unfold Renderer.Eval at ev
    exact ⟨_,by simp [Block.eval,ev,put_],st.assigned target _,id,.set trivial⟩
  · cases form; cases done; cases ok
    have ev := Floating.eval_sign (rawLoad st kind.2.2 home read)
    obtain ⟨saved,paired⟩ := rawStore st kind.1 target (IEEE.negate _ x)
    unfold Renderer.Eval at ev
    exact ⟨_,by simp [Block.eval,ev,saved],paired,id,.set trivial⟩
  · obtain ⟨shape,edit⟩ := kind
    split at form
    · cases ‹IEEE.Precision› <;> try contradiction
      cases form
      have written_ := checkedBits (yes:=C.label y) (no:=C.label n) (projectedWord st home read _)
        (writable shape edit target)
      by_cases fits : x.toNat < 2^IEEE.Precision.binary32.width <;>
        simp only [fits,if_true,if_false,pure,Except.pure] at done <;> cases done <;> cases ok
      · refine ⟨_,?_,(imported st shape target fits).2,id,.set trivial⟩
        simp [Block.eval,C.Objects.Machine.fragment,written_,fits,written,position target,
          C.Objects.Machine.replaced,ObjectC.Machine.word_cast]
      · refine ⟨_,?_,st,id,.same⟩
        simp [Block.eval,C.Objects.Machine.fragment,written_,fits,C.Objects.Machine.restored]
    · rename_i total
      cases form
      have fit := Floating.import_fits home (st.arg read home) total
      simp only [fit,if_true,pure,Except.pure] at done
      cases done
      cases ok
      have ev := st.arg read home
      obtain ⟨saved,paired⟩ := imported st shape target fit
      unfold ObjectC.Machine.Eval at ev
      exact ⟨_,by simp [Block.eval,ev,saved],paired,id,.set trivial⟩

theorem single (st : Match ctx base m s c) (h : ObjectC.Group.extra bounds size ctx y n body op)
    (pos : bounds = false → Views.Positioned s op) (range_ : size = false → Views.Narrow s op)
    (ran : runOp policy s m op = .ok out) :
    Follows ctx base m c (ObjectC.Machine.writesSlot op) out (C.label y) (C.label n)
      (body.eval ctx.vars c m.regions base) := by
  unfold ObjectC.Group.extra at h
  split at h
  · exact byteLoad st h ran (fun skip _ _ old read => pos skip (width := 1) rfl old read)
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
      exact Views.testedWrite (byteRoom _ view (st.arg read index)) (st.wordArg read_ source)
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
  · exact singleBits st h ran

end ViveProofs.Renderer.Objects.Group
