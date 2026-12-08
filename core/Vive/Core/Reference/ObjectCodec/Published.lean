-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Observed
import Vive.Core.Reference.ObjectCodec.Selection
import Vive.Core.Reference.ObjectCodec.Lens

namespace Vive.Core.Reference.ObjectCodec
open ObjectShape (Projection)
local instance : ByteOrigin.Measure := ByteOrigin.Measure.bytes
variable {p : Checked} {m : Memory} {f : Machine.Frame} {pr : Projection} {out : Effect}

/-- The named path, its concrete ordinal route, the enclosing logical
    value and the descriptor actually published by a projection. -/
structure Published (p : Checked) (f : Machine.Frame) (m : Memory) (dst src : Nat) (idx : Arg) (pr : Projection) (out : Effect) where
  decl : Declaration (types p f.proc) dst src pr
  parent : ByteView
  index : UInt64
  root : Value
  source : readByteView f.slots src = .ok parent
  position : readArg f.slots idx = .ok index
  focus : Focus decl.resolution m parent index.toNat root
  result : out = ⟨true, f.slots.set! dst (some (.byteView (projection pr parent index.toNat))), m⟩
  descriptor : readByteView out.slots dst = .ok (projection pr parent index.toNat)

/-- An observed success yields the initialized projected window and
    an interpretation of every element as a field of the parent. -/
theorem Current.published (here : Current p f m) (typed : ((types p f.proc).ty dst).isTypedView)
    (site : f.proc.code[f.pc]? = some (.step (.object (.project dst src idx pr)) y n))
    (ran : runOp policy f.slots m (.object (.project dst src idx pr)) = .ok out) (success : out.ok) :
    Nonempty (Published p f m dst src idx pr out) := by
  obtain ⟨v, i, read, at_, selected⟩ := here.observedProject site ran
  rcases selected with ⟨x, represented, rfl⟩ | ⟨_, rfl⟩
  · obtain ⟨layout, spec⟩ := here.declared site
    obtain ⟨d⟩ := declaration typed spec
    have width : dst < f.slots.size := by rw [here.backed.width]; simpa [types, Typing.env] using d.place
    refine ⟨⟨d, v, i, x, read, at_, ⟨layout, here.parentRegion site read, represented⟩, rfl, ?_⟩⟩
    simp [readByteView, liveAt, Array.set!_eq_setIfInBounds, width, pure, Except.pure, bind, Except.bind]
  · contradiction

/-- A byte window covers the entire plain member at its declared offset.
    As for a typed projection, the complete parent must have decoded. -/
theorem Current.publishedBytes (here : Current p f m) (bytes : ((types p f.proc).ty dst).isByteView)
    (site : f.proc.code[f.pc]? = some (.step (.object (.project dst src idx pr)) y n))
    (ran : runOp policy f.slots m (.object (.project dst src idx pr)) = .ok out) (success : out.ok) :
    ∃ (d : ByteDeclaration (types p f.proc) dst src pr) (v : ByteView) (i : UInt64) (x : Value),
      readByteView f.slots src = .ok v ∧ readArg f.slots idx = .ok i ∧
      ValueAt pr.parent m v i.toNat x ∧ out.mem = m ∧
      readByteView out.slots dst = .ok ⟨v.region,address pr.parent v i.toNat + pr.offset,d.member.layout.size⟩ := by
  obtain ⟨v,i,read,at_,selected⟩ := here.observedProject site ran
  rcases selected with ⟨x,represented,rfl⟩ | ⟨_,rfl⟩
  · obtain ⟨d⟩ := byteDeclaration bytes (here.declared site).2
    have width : dst < f.slots.size := by rw [here.backed.width]; simpa [types, Typing.env] using d.place
    refine ⟨d,v,i,x,read,at_,represented,rfl,?_⟩
    simp [readByteView, liveAt, Array.set!_eq_setIfInBounds, width, pure, Except.pure, bind, Except.bind,
      projection,d.resolution.count]
  · contradiction

theorem Published.memory (made : Published p f m dst src idx pr out) : out.mem = m := congrArg Effect.mem made.result

/-- Reading the emitted descriptor yields exactly the child selected
    by the source names and the optional fixed-array index. -/
theorem Published.read (made : Published p f m dst src idx pr out)
    (type_ : Typing.Object (types p f.proc) (.read target dst arg s))
    (index : readArg out.slots arg = .ok j) (fit : j.toNat < pr.count) :
    ∃ x, readFields made.root (made.decl.route.indices j.toNat) = .ok x ∧
      runOp policy out.slots out.mem (.object (.read target dst arg s)) = .ok ⟨true,out.slots.set! target (some x),out.mem⟩ := by
  rw [made.decl.reader type_, made.memory]
  exact made.focus.read made.descriptor index fit

theorem Published.write (made : Published p f m dst src idx pr out)
    (type_ : Typing.Object (types p f.proc) (.write dst arg value s))
    (index : readArg out.slots arg = .ok j) (fit : j.toNat < pr.count)
    (source : liveAt out.slots value = .ok item) (ext : made.parent.external) (valid : Representable s item) :
    ∃ next, replace made.root (made.decl.route.indices j.toNat) item = some next ∧
      let updated := rewritten pr.parent m made.parent made.index.toNat next
      runOp policy out.slots out.mem (.object (.write dst arg value s)) = .ok ⟨true,out.slots,updated⟩ ∧
        Focus made.decl.resolution updated made.parent made.index.toNat next := by
  rw [(made.decl.writer type_).2] at valid ⊢
  rw [made.memory]
  exact made.focus.write made.descriptor index fit source ext valid

end Vive.Core.Reference.ObjectCodec
