-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Arrays.Execution
import Vive.Core.Native.ObjectC.Group.Packed
import Vive.Core.Native.ObjectC.Machine.Mixed
import Vive.Core.CopyBytes.Fields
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

/-- The selected octets in a stack frame have the same packed
    interpretation under either host order and portable decoding. -/
theorem octetHost (profile : C.ByteIO.Host) (l : ByteLayout) (p : C.Objects.Machine.Loan) (i : Nat) :
    C.Objects.Arrays.readOctets profile l p i = C.Objects.Arrays.readOctets C.Views.Packed.portable l p i := by
  let v : ByteView := ⟨0,p.off,p.length⟩
  let m : Memory := {regions := #[p.captured]}
  exact (Renderer.ByteIO.read_eq l profile v m i).trans (Renderer.ByteIO.read_eq l C.Views.Packed.portable v m i).symm

/-- Both preprocessor arms have identical heaps, values and
    continuations, on either host byte order. -/
theorem host (profile : C.ByteIO.Host) :
    packed profile vs c bytes t = packed C.Views.Packed.portable vs c bytes t := by
  simp only [packed,Views.Packed.reads profile,Views.Packed.writes profile]

theorem byteKeep (edit : Interleaving.Confined range_ m m')
    (fixed : ∀ {i}, req.borrowed.contains i → m'.regions[i]? = m.regions[i]?) : Keeps req m m' := by
  intro ctx base slots vals same st
  subst req
  apply st.preserved _ fixed
  intro d w ro live
  exact ⟨⟨edit.valid live.resident.valid,by rw [edit.stored_extent]; exact live.resident.extent⟩,
    by rw [edit.stored_extent]; exact live.span,live.alignment,live.protectedRegion⟩

theorem byteResident (d : C.Objects.View) (live : Live ctx.alignments base m d 1)
    (same : ObjectC.logical d = v) : Renderer.Views.Encodes (ptr d) v ∧ Interleaving.valid m v := by
  subst v
  exact ⟨⟨rfl,rfl,.inl rfl⟩,live.resident.valid⟩

theorem keepsWrite (live : Live ctx.alignments base m d 1) (same : ObjectC.logical d = v)
    (room : n + l.bytes ≤ v.length) : Keeps ctx.alignments m (RepeatedStores.writeField v m n w l) := by
  apply byteKeep (Interleaving.field (word := w) v (byteResident d live same).2 room)
  intro i held
  have ne : d.region ≠ i := fun eq => Bool.noConfusion (live.protectedRegion.symm.trans (eq.symm ▸ held))
  simp [RepeatedStores.writeField,←same,ObjectC.logical,ByteRegion.set,ne]

private theorem staged (name : ctx.mixedWords.arg a = some expr) (ev : Workers.WordVal get_ expr x) :
    Workers.WordVal (C.Views.Packed.locals get_ i v) expr x := by
  cases a with
  | lit n => cases name; exact ev
  | reg k =>
    obtain ⟨_,_,end_⟩ := Option.bind_eq_some.mp name
    split at end_ <;> cases end_ <;> exact ev

theorem byteLength (view : C.Objects.Machine.descriptor vars c p = some d) :
    Workers.WordVal (C.Objects.Machine.lookup vars c) (.load (.outer (.field p "len"))) d.length := by
  obtain ⟨x,get,seen⟩ := Option.bind_eq_some.mp view
  cases x <;> cases seen
  obtain ⟨_,idx,got⟩ := Option.bind_eq_some.mp get
  unfold Option.join at got
  simp [Workers.WordVal,Renderer.Eval,C.Scalar.Expr.eval,C.Objects.Machine.lookup,idx,C.Objects.Machine.view,got]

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
    obtain ⟨enc,valid⟩ := byteResident d live same
    have val := integer (st.arg read index)
    have len : d.length.toNat = v.length := enc.length
    have enough : bounds = false → x.toNat + l.bytes ≤ d.length.toNat := fun no =>
      len.symm ▸ pos no (width := l.bytes) rfl get read
    have test_ := readTest (no := n) read (byteLength view) enough
    rw [←guard_,len] at test_
    by_cases fail : v.length < x.toNat + l.bytes
    · simp [runOp,get,read,fail,bind,Except.bind,pure,Except.pure] at ran
      cases ran
      exact ⟨_,by simp [packed,val,C.Views.Packed.arg,←action,test_,fail],st,id,.same⟩
    simp [runOp,get,read,fail,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    have loaded := Renderer.Views.Packed.load (i := x) (skip := 0) (l := l) enc (.inr valid) (by omega) profile
    obtain ⟨saved,assigned⟩ := st.field dest (CopyBytes.value_fits v m x.toNat l)
    refine ⟨_,?_,assigned,id,.set trivial⟩
    simp [packed,val,C.Views.Packed.arg,←action,test_,fail,view,layout,skip,loaded,shift,next,saved]
  · rename_i dst idx rhs l
    obtain ⟨layout,kind,name,editable,index,operand,guard_⟩ := shape
    obtain ⟨r,source,act⟩ := Option.map_eq_some'.mp operand
    obtain ⟨v,x,w,get,read,read_,_⟩ := RepeatedStores.store_frame ran
    obtain ⟨d,same,live,view⟩ := st.view get kind name
    obtain ⟨enc,valid⟩ := byteResident d live same
    have val := integer (st.arg read index)
    have rhs_ := integer (staged (i := x) (v := none) source (st.wordArg read_ source))
    have len : d.length.toNat = v.length := enc.length
    have enough : bounds = false → x.toNat + l.bytes ≤ d.length.toNat := fun no =>
      len.symm ▸ pos no (width := l.bytes) rfl get read
    have test_ := writeTest (no := n) read (byteLength view) enough (fun no => range_ no read_)
    rw [←guard_,len] at test_
    by_cases fail : v.length < x.toNat + l.bytes ∨ l.maxValue < w
    · have bad : ¬(x.toNat+l.bytes ≤ v.length ∧ w ≤ l.maxValue ∧ v.external) := by
        intro fits
        exact fail.elim (Nat.not_lt.mpr fits.1) (UInt64.not_lt.mpr fits.2.1)
      rw [RepeatedStores.refused_field get read read_ bad] at ran
      cases ran
      exact ⟨_,by simp [packed,val,C.Views.Packed.arg,←act,rhs_,test_,fail],st,id,.same⟩
    have room : x.toNat+l.bytes ≤ v.length := by omega
    have small : w ≤ l.maxValue := by simpa using (not_or.mp fail).2
    rw [RepeatedStores.run_store_field get read read_ room small enc.external] at ran
    cases ran
    have written := Renderer.Views.Packed.store (i := x) (skip := 0) (l := l) enc (.inr valid) room profile w
    have stable : Keeps ctx.alignments m (RepeatedStores.writeField v m x.toNat w l) := by
      exact fun {_ _ _ _ eq} => keepsWrite live same room (_same := eq)
    exact ⟨_,by simp [packed,val,C.Views.Packed.arg,←act,rhs_,test_,fail,view,layout,skip,editable,written,next,guard],stable (_same := rfl) st,@stable,.same⟩
  · contradiction

end ViveProofs.Renderer.Objects.Group
