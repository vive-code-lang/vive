-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Arrays.Effects
import Vive.Core.Reference.ObjectCodec.Edit

namespace Vive.Core.Native.ObjectC.Arrays
open Reference
open Machine (Scope Cells Match Packed Segment)
open Locals (Bound Frozen)
open C.Objects.Arrays (Elements)
open C.Objects.Machine (Loan)
variable {p : Loan} {t : ObjectShape} {ctx : Scope} {s : Slots} {c : Cells} {cells next : Subarray Value} {e : Elements}
open Locals (target)
open Reference.ObjectCodec (aligned Image)
open C.Objects (memcpy memcpy_in memcpy_out)
open C.Objects.Arrays (Action)
variable {before next_ : ByteArray}

/-- After an indexed whole-element assignment, its representation
    comes from the right-hand side. Each sibling retains its value. -/
theorem overwritten (shape : aligned (.array n t)) (body : Packed before (.array n t) 0 (.record xs))
    (i : Nat) (hit : i < n) (room : (i+1)*t.layout.size ≤ before.size)
    (fresh : Packed next_ t 0 v) (width : next_.size = t.layout.size) :
    Packed (memcpy next_ before 0 (i*t.layout.size) t.layout.size) (.array n t) 0 (.record (xs.set i v)) := by
  have pos : (ObjectCodec.parts (.array n t))[i]? = some (t,i*t.layout.size) := by simp [ObjectCodec.parts,hit]
  rw [Nat.add_mul,Nat.one_mul] at room
  apply Image.replaced body shape pos
  · apply fresh.move (by simpa [aligned] using shape)
    intro k fit b had
    have small := fit.inside.2
    simp only [Nat.zero_add] at small ⊢
    exact (memcpy_in small (by omega) (by omega)).trans had
  · intro j away
    exact memcpy_out (by simpa using away)

variable (st : Match ctx base m s c) (pins_ : Frozen passed need ctx c outer pins) (shape : Matches reg ctx e t)
variable (count : e.count = some n) (direct : e.source.indirect = false)

include st shape count direct in
private theorem initial (read : liveAt s e.source.slot = .ok v) :
    ∃ vs data, v = .record vs ∧ vs.length = n ∧
      ctx.kind e.source.slot = .object (.array n t) ∧ data.size = (ObjectShape.array n t).layout.size ∧
      Packed data (.array n t) 0 (.record vs) ∧ e.fetch c outer = some ⟨e.source.slot,0,.inline data,0,n⟩ := by
  have pro := shape.parent
  simp only [basis,count,Locals.Parent,Locals.kind,direct,Bool.false_eq_true,↓reduceIte] at pro
  obtain ⟨_,where_,hold⟩ := st.live (Machine.Scope.named pro.1.1) read
  rw [pro.1.1] at hold
  cases hold with
  | @packed _ _ data size image =>
    obtain ⟨vs,rfl,len⟩ := Locals.card image
    refine ⟨vs,data,rfl,len,pro.1.1,size,image,?_⟩
    have extent : n*e.width ≤ data.size := by simp [size,shape.extent,ObjectShape.layout]
    simp [Elements.fetch,count,C.Objects.Locals.Source.locate,C.Objects.Locals.Source.owner,direct,C.Objects.Machine.Backing.get?,
      pro.2,where_,extent,guard]

private theorem install {i j : Nat} (st : Match ctx base m s c) (read : liveAt s j = .ok v)
    (ty : ctx.kind j = target t) (width : e.width = t.layout.size) (storage : C.Objects.Storage.named e.element = stage t)
    (body : Packed before (.array n t) 0 (.record xs)) (shape : aligned (.array n t))
    (inside : i < n) (room : (i+1)*t.layout.size ≤ before.size) :
    ∃ data, (C.Objects.Arrays.piece e (i*t.layout.size) j).install c before = some data ∧ data.size = before.size ∧
      Packed data (.array n t) 0 (.record (xs.set i v)) := by
  obtain ⟨source,actual,size,repr⟩ := Locals.bytes (k := i*t.layout.size) st read ty
  have eq : C.Objects.Arrays.piece e (i*t.layout.size) j = Locals.piece ((t,i*t.layout.size),j) := by
    simp [C.Objects.Arrays.piece,Locals.piece,width,storage]
  refine ⟨_,?_,C.Objects.memcpy_size,overwritten shape body i inside room repr size⟩
  rw [eq]
  simp only [C.Objects.Locals.Piece.install,actual,bind,Option.bind]
  rw [Nat.add_mul,Nat.one_mul] at room
  simp [Locals.piece,size,room,guard]

include st pins_ shape count direct in
/-- A successful exchange writes the previous value to the incoming
    value cell and the new value to the element. An invalid index
    changes neither location. Outstanding loans keep their backing. -/
theorem exchanged (elem : ctx.kind val = target t) (idx : ctx.words.arg j = some x)
    (a : Locals.free pins (some e.source.slot)) (b : Locals.free pins (some val))
    (ran : runOp policy s m (.exchange e.source.slot j val) = .ok out) :
    Follows passed need ctx base m c outer pins (.exchange e.source.slot j val) (.exchange e x val yes no) out yes no := by
  obtain ⟨_,live,tail⟩ := Result.bind_ok ran
  obtain ⟨vs,data,rfl,len,kind_,extent,image,fetch⟩ := initial (outer := outer) st shape count direct live
  obtain ⟨i,index,more⟩ := Result.bind_ok tail
  have lookup := Machine.Eval.word (base := base) (st.arg index idx)
  by_cases hit : i.toNat < n
  · have path : ObjectCodec.Path (.array n t) [i.toNat] t (i.toNat*t.layout.size) := ObjectCodec.Path.item hit
    obtain ⟨old,replace,sel⟩ := path.load image
    have read := Locals.selected vs replace
    simp only [read] at more
    obtain ⟨v,rhs,done⟩ := Result.bind_ok more
    cases done
    have shape_ : aligned (.array n t) := by simp [aligned,shape.valid]
    have room : (i.toNat+1)*t.layout.size ≤ data.size := by
      rw [extent,ObjectShape.layout]
      exact Nat.mul_le_mul_right _ hit
    obtain ⟨bytes,put,sz,field_⟩ := install st rhs elem shape.extent shape.storage image shape_ hit room
    let ptr : Loan := ⟨e.source.slot,i.toNat*t.layout.size,.inline data,0,1⟩
    let value := C.Objects.Locals.copy (stage t) ptr t.layout.size
    let interim := c.set! e.source.slot (some (.inline bytes))
    have alloc : Machine.Holds ctx.alignments base m (ctx.kind e.source.slot) (.record (vs.set i.toNat v)) (.inline bytes) := by
      rw [kind_]; exact .packed (sz.trans extent) field_
    have item : Machine.Holds ctx.alignments base m (ctx.kind val) old value := by
      rw [elem]
      apply Locals.materialize (by simpa [ptr] using sel) shape.valid
      simpa [ptr,Nat.add_mul] using room
    have first := st.updated (Machine.Scope.named kind_) alloc
    have other : val < ctx.vars.length := Machine.Scope.named elem (by unfold target; cases stage t <;> intro e <;> cases e)
    have held : Frozen passed need ctx interim outer pins := pins_.update (.set trivial) a (fun _ h => h) (Locals.silent rfl)
    have kept : Frozen passed need ctx (interim.set! val (some value)) outer pins :=
      held.update (.set Locals.numeric) b (fun _ h => h) (Locals.silent rfl)
    refine ⟨_,rfl,?_,first.updated other item,kept,Locals.silent rfl,.both⟩
    simp [Action.eval,lookup,fetch,hit,C.Objects.Arrays.exchange,C.Objects.Arrays.item,C.Objects.Arrays.narrow,
      shape.extent,shape.storage,put,ptr,value]
  · have bound : ¬i.toNat < vs.length := by rwa [len]
    simp only [runOp,live,index,getElem?_neg vs i.toNat bound,bind,Except.bind,pure,Except.pure] at ran
    cases ran
    exact ⟨c,rfl,by simp [Action.eval,lookup,fetch,hit],st,pins_,Locals.silent rfl,.same⟩

end Vive.Core.Native.ObjectC.Arrays
