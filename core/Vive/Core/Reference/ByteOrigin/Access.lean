-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ByteOrigin.Reads

namespace Vive.Core.Reference.ByteOrigin
open Interleaving
open Objects (scale MemberByte)
variable {p : Checked} {f : Machine.Frame} {v : ByteView} {m : Memory} {shape : ObjectShape}

local instance : Measure := Measure.bytes

/-- Each element in an object view occupies a contiguous interval
    measured at the stride used by the selected instruction. -/
theorem element (backed : Interleaving.valid m (scale v size)) (fit : i < v.length) :
    Addressed m (scale v size) (i * size) size :=
  addressed backed (by simpa [scale, Nat.add_mul] using Nat.mul_le_mul_right size (show i + 1 ≤ v.length from fit))

theorem Spans.region (proof : Spans p f m) (site : f.proc.code[f.pc]? = some (.step op y n))
    (mem : i ∈ uses op) (read : readByteView f.slots i = .ok v) (width : stride p f.proc i = size) :
    Interleaving.valid m (scale v size) := by
  simpa only [span, width, extent_scale] using proof.valid site i mem v (Present.here (readByteView_iff.mp read))

/-- A new descriptor stays within its parent, measured in bytes on both sides. -/
theorem Spans.objectView (proof : Spans p f m)
    (site : f.proc.code[f.pc]? = some (.step (.object (.view dst src off count opening)) y n))
    (ran : runOp policy f.slots m (.object (.view dst src off count opening)) = .ok out) :
    out.slots = f.slots ∨ ∃ parent child, readByteView f.slots src = .ok parent ∧
      out.slots = f.slots.set! dst (some (.byteView child)) ∧
      Within (scale parent opening.parentStride) (scale child opening.childStride) ∧
      Interleaving.valid out.mem (scale child opening.childStride) := by
  rcases Objects.openedRange ran with same | ⟨u,c,read,write,region,lower,upper⟩
  · exact .inl same
  obtain ⟨width,_⟩ := Bool.and_eq_true_iff.mp (proof.body.dimensions site rfl)
  have backing := proof.region site (.head _) read (beq_iff_eq.mp width)
  have within : Within (scale u opening.parentStride) (scale c opening.childStride) := ⟨region,lower,upper⟩
  have effect := Reference.Backing.extents ran rfl rfl
  exact .inr ⟨u,c,read,write,within,effect.backed (within.backed backing)⟩

/-- A read at an in-range element returns precisely the decoded
    object, refusing if the bytes violate a field's domain. -/
theorem Spans.objectRead (proof : Spans p f m) (site : f.proc.code[f.pc]? = some (.step (.object (.read dst src idx shape)) y n))
    (read : readByteView f.slots src = .ok v) (index : readArg f.slots idx = .ok i) (fit : i.toNat < v.length) :
    let size := shape.layout.size
    let pos := i.toNat * size
    let decoded := readObject shape m.regions[v.region]! (v.start + pos)
    Addressed m (scale v size) pos size ∧ runOp policy f.slots m (.object (.read dst src idx shape)) =
      .ok (decoded.elim ⟨false, f.slots, m⟩ fun x => ⟨true, f.slots.set! dst (some x), m⟩) := by
  have width : stride p f.proc src = shape.layout.size := beq_iff_eq.mp (proof.body.dimensions site rfl)
  refine ⟨element (proof.region site (.head _) read width) fit, ?_⟩
  simp only [runOp, objectOp, read, index, bind, Except.bind, Nat.not_le.mpr fit, if_false, pure, Except.pure]
  cases readObject shape m.regions[v.region]! (v.start + i.toNat * shape.layout.size) <;> rfl

/-- Stores initialize the scalar members at their encoded offsets.
    Untouched bytes include the padding inside a product. -/
theorem Spans.objectWrite (proof : Spans p f m) (site : f.proc.code[f.pc]? = some (.step (.object (.write dst idx src shape)) y n))
    (read : readByteView f.slots dst = .ok v) (index : readArg f.slots idx = .ok i) (fit : i.toNat < v.length)
    (live : liveAt f.slots src = .ok item) (external : v.external) :
    let size := shape.layout.size
    let pos := i.toNat * size
    let data := m.regions[v.region]!
    let bytes := writeObject shape data (v.start + pos) item
    let next := {m with regions := v.region.set m.regions bytes}
    Addressed m (scale v size) pos size ∧ runOp policy f.slots m (.object (.write dst idx src shape)) =
      .ok ⟨true, f.slots, next⟩ ∧ Confined (covers (scale v size)) m next ∧
      (∀ j, ¬ MemberByte j shape (v.start + pos) → bytes.data[j]? = data.data[j]?) := by
  obtain ⟨width, layout⟩ := Bool.and_eq_true_iff.mp (proof.body.dimensions site rfl)
  have region : Interleaving.valid m (scale v shape.layout.size) := proof.region site (.tail _ (.head _)) read (beq_iff_eq.mp width)
  have stored := proof.typed src item (FrameOccupancy.Composition.source_slot live)
  have raw : runOp policy f.slots m (.object (.write dst idx src shape)) = .ok ⟨true, f.slots,
      {m with regions := v.region.set m.regions (writeObject shape m.regions[v.region]! (v.start + i.toNat * shape.layout.size) item)}⟩ := by
    simp [runOp, objectOp, read, index, live, bind, Except.bind, Nat.not_le.mpr fit, external, pure, Except.pure]
  obtain ⟨_, desc, frame⟩ := Objects.written raw layout (proof.typed src)
  cases Except.ok.inj (read.symm.trans desc)
  exact ⟨element region fit, raw, frame, Objects.untouched stored layout _ _⟩

/-- A member projection first decodes a complete, backed parent.
    Every byte of the projected array lies inside that very element. -/
theorem Spans.objectProject (proof : Spans p f m)
    (site : f.proc.code[f.pc]? = some (.step (.object (.project dst src idx pr)) y n))
    (read : readByteView f.slots src = .ok v) (index : readArg f.slots idx = .ok i) (fit : i.toNat < v.length) :
    let size := pr.parent.layout.size
    let pos := i.toNat * size
    let start := v.start + pos
    let parent : ByteView := ⟨v.region, start, size⟩
    let child : ByteView := ⟨v.region, start + pr.offset, pr.count⟩
    Addressed m (scale v size) pos size ∧ Within parent (scale child pr.layout.size) ∧ Interleaving.valid m (scale child pr.layout.size) ∧
      runOp policy f.slots m (.object (.project dst src idx pr)) =
        .ok (if (readObject pr.parent m.regions[v.region]! start).isNone then ⟨false, f.slots, m⟩
             else ⟨true, f.slots.set! dst (some (.byteView child)), m⟩) := by
  obtain ⟨both, within⟩ := Bool.and_eq_true_iff.mp (proof.body.dimensions site rfl)
  have width : stride p f.proc src = pr.parent.layout.size := beq_iff_eq.mp (Bool.and_eq_true_iff.mp both).1
  have room : pr.offset + pr.count * pr.layout.size ≤ pr.parent.layout.size := of_decide_eq_true within
  have region := proof.region site (.head _) read width
  let pos := v.start + i.toNat * pr.parent.layout.size
  let parent : ByteView := ⟨v.region, pos, pr.parent.layout.size⟩
  let child : ByteView := ⟨v.region, pos + pr.offset, pr.count⟩
  have row : Within (scale v pr.parent.layout.size) parent := by
    have ok := Nat.mul_le_mul_right pr.parent.layout.size (show i.toNat + 1 ≤ v.length from fit)
    simp only [Nat.add_mul, Nat.one_mul] at ok
    exact ⟨rfl, by simp [scale, parent, pos], by simp only [scale, parent, pos]; omega⟩
  have sub : Within parent (scale child pr.layout.size) :=
    ⟨rfl, by simp [parent, child, scale], by simp only [parent, child, scale]; omega⟩
  refine ⟨element region fit, sub, (row.then sub).backed region, ?_⟩
  simp only [runOp, objectOp, read, index, bind, Except.bind, Nat.not_le.mpr fit, if_false, pure, Except.pure]
  split <;> rfl

end Vive.Core.Reference.ByteOrigin
