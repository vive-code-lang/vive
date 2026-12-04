-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Group.Packed
import Vive.Core.Native.ObjectC.Machine.Publication
import ViveProofs.Renderer.Views.Packed.Host
import ViveProofs.Renderer.Views.Packed.Guards
import ViveProofs.Renderer.Views.ByteSteps

namespace ViveProofs.Renderer.Objects.Group
open Vive Vive.Core Reference Native ObjectC.Group
open ObjectC.Machine (Scope Match Keeps Follows Live)
open C.Objects.Machine (packed ptr)
open Renderer.Views (Positioned Narrow Encodes Backed integer)
open Renderer.Views.Packed (readTest writeTest load store)
variable {ctx : Scope} {s : Slots} {m : Memory} {t : C.Views.Packed}

/-- Both preprocessor arms have identical heaps, values and
    continuations, on either host byte order. -/
theorem host (profile : C.ByteIO.Host) :
    packed profile vs c bytes t = packed C.Views.Packed.portable vs c bytes t := by
  simp only [packed,Views.Packed.reads profile,Views.Packed.writes profile]

private theorem keep (edit : Interleaving.Confined range_ m m') : Keeps m m' := by
  intro ctx base slots vals st
  refine ⟨st.width,st.size,st.fits,?_⟩
  intro i v hi hv
  obtain ⟨u,at_,ok⟩ := st.has hi hv
  refine ⟨u,at_,?_⟩
  generalize ctx.kind i = kind at ok ⊢
  cases ok with
  | number val normalized => exact .number val normalized
  | packed width val => exact .packed width val
  | external e => exact .external e
  | empty z => exact .empty z
  | slice h live => exact .slice h live
  | loan extent val => exact .loan extent val
  | view live =>
    exact .view ⟨⟨edit.valid live.resident.valid,by rw [edit.extent]; exact live.resident.extent⟩,
      by rw [edit.extent]; exact live.span,live.alignment⟩

private theorem resident (d : C.Objects.View) (live : Live ctx.alignments base m d 1)
    (same : ObjectC.logical d = v) : Renderer.Views.Encodes (ptr d) v ∧ Interleaving.valid m v := by
  subst v
  exact ⟨⟨rfl,.inl rfl⟩,by simpa [Interleaving.Objects.scale] using live.resident.valid⟩

private theorem staged (name : ctx.words.arg a = some expr) (ev : Workers.WordVal get_ expr x) :
    Workers.WordVal (C.Views.Packed.locals get_ i v) expr x := by
  cases a with
  | lit n => cases name; exact ev
  | reg k =>
    obtain ⟨_,_,end_⟩ := Option.bind_eq_some.mp name
    cases end_
    exact ev

private theorem length (view : C.Objects.Machine.descriptor vars c p = some d) :
    Workers.WordVal (C.Objects.Machine.lookup vars c) (.load (.outer (.field p "len"))) d.length := by
  simp [Workers.WordVal,Renderer.Eval,C.Scalar.Expr.eval,C.Objects.Machine.lookup,view]

/-- Follow the entire packed statement on the reference memory.
    Bounds and narrowing facts are required exactly when the
    corresponding check is absent in the parsed statement. -/
theorem transferField (st : Match ctx base m s c) (h : fullField bounds size ctx t y n op)
    (pos : bounds = false → Positioned s op) (range_ : size = false → Narrow s op)
    (ran : runOp policy s m op = .ok out) :
    Follows ctx base m c (ObjectC.Machine.writesSlot op) out (C.label y) (C.label n)
      ((packed profile ctx.vars c m.regions t).map .running) := by
  obtain ⟨next,skip,shift,shape⟩ := h
  unfold field at shape
  split at shape
  · rename_i dst src idx l
    obtain ⟨layout,kind,name,index,target,guard_⟩ := shape
    obtain ⟨p,dest,action⟩ := Option.map_eq_some'.mp target
    obtain ⟨v,get,more⟩ := Result.bind_ok ran
    obtain ⟨x,read,_⟩ := Result.bind_ok more
    obtain ⟨d,same,live,view⟩ := st.view get kind name
    obtain ⟨enc,valid⟩ := resident d live same
    have val := integer (st.arg read index)
    have len : d.length.toNat = v.length := enc.length
    have enough : bounds = false → x.toNat + l.bytes ≤ d.length.toNat := fun no =>
      len.symm ▸ pos no (width := l.bytes) rfl get read
    have test_ := readTest (no := n) read (length view) enough
    rw [←guard_,len] at test_
    by_cases fail : v.length < x.toNat + l.bytes
    · simp [runOp,get,read,fail,bind,Except.bind,pure,Except.pure] at ran
      cases ran
      exact ⟨_,by simp [packed,val,C.Views.Packed.arg,←action,test_,fail],st,id,.same⟩
    simp [runOp,get,read,fail,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    have loaded := Renderer.Views.Packed.load (i := x) (skip := 0) (l := l) enc (.inr valid) (by omega) profile
    have saved := st.put dest (v.wordAt m x.toNat l)
    refine ⟨_,?_,st.assigned dest (v.wordAt m x.toNat l),id,.set trivial⟩
    simp [packed,val,C.Views.Packed.arg,←action,test_,fail,view,layout,skip,loaded,shift,next,saved]
  · rename_i dst idx rhs l
    obtain ⟨layout,kind,name,editable,index,operand,guard_⟩ := shape
    obtain ⟨r,source,act⟩ := Option.map_eq_some'.mp operand
    obtain ⟨v,get,more⟩ := Result.bind_ok ran
    obtain ⟨x,read,tail⟩ := Result.bind_ok more
    obtain ⟨w,read_,_⟩ := Result.bind_ok tail
    obtain ⟨d,same,live,view⟩ := st.view get kind name
    obtain ⟨enc,valid⟩ := resident d live same
    have val := integer (st.arg read index)
    have rhs_ := integer (staged (i := x) (v := none) source (st.arg read_ source))
    have len : d.length.toNat = v.length := enc.length
    have enough : bounds = false → x.toNat + l.bytes ≤ d.length.toNat := fun no =>
      len.symm ▸ pos no (width := l.bytes) rfl get read
    have test_ := writeTest (no := n) read (length view) enough (fun no => range_ no read_)
    rw [←guard_,len] at test_
    by_cases fail : v.length < x.toNat + l.bytes ∨ l.maxValue < w
    · simp [runOp,get,read,read_,fail,bind,Except.bind,pure,Except.pure] at ran
      cases ran
      exact ⟨_,by simp [packed,val,C.Views.Packed.arg,←act,rhs_,test_,fail],st,id,.same⟩
    have room : x.toNat+l.bytes ≤ v.length := by omega
    have small : w ≤ l.maxValue := by simpa using (not_or.mp fail).2
    rw [RepeatedStores.run_store_field get read read_ room small] at ran
    cases ran
    have written := Renderer.Views.Packed.store (i := x) (skip := 0) (l := l) enc (.inr valid) room profile w
    have stable : Keeps m (RepeatedStores.writeField v m x.toNat w l) := keep (Interleaving.field (word := w) v valid room)
    exact ⟨_,by simp [packed,val,C.Views.Packed.arg,←act,rhs_,test_,fail,view,layout,skip,editable,written,next,guard],stable st,stable,.same⟩
  · contradiction

end ViveProofs.Renderer.Objects.Group
