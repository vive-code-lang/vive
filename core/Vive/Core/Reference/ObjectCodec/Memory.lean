-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Unique

namespace Vive.Core.Reference.ObjectCodec
open Interleaving (valid)
variable {s : ObjectShape} {m : Memory} {input : Slots} {v : ByteView}

def address (shape : ObjectShape) (view : ByteView) (i : Nat) := view.start + i * shape.layout.size

theorem room (ok : valid m (v.extent s.layout.size)) (hit : i < v.length) :
    address s v i + s.layout.size ≤ m.regions[v.region]!.size := by
  have end_ := Nat.mul_le_mul_right s.layout.size (show i + 1 ≤ v.length from hit)
  have range := ok.2.1
  simp only [ByteView.extent_eq, Nat.add_mul, Nat.one_mul, address] at *
  omega

def ValueAt (s : ObjectShape) (m : Memory) (v : ByteView) (i : Nat) (item : Value) :=
  i < v.length ∧ Stored m.regions[v.region]! s (address s v i) item

/-- Reads and projections publish a result exactly when the element
    contains a representable value. A projection publishes its derived
    descriptor after checking the representation of the whole parent. -/
def Reading (s : ObjectShape) (m : Memory) (v : ByteView) (i : Nat) (slots : Slots)
    (publish : Value → Slots) (out : Effect) :=
  (∃ x, ValueAt s m v i x ∧ out = ⟨true, publish x, m⟩) ∨
    ((¬∃ x, ValueAt s m v i x) ∧ out = ⟨false, slots, m⟩)

def projection (pr : ObjectShape.Projection) (v : ByteView) (i : Nat) : ByteView :=
  ⟨v.region, address pr.parent v i + pr.offset, pr.count⟩

private def sample (m : Memory) (s : ObjectShape) (v : ByteView) (i : Nat) :=
  if i < v.length then readObject s m.regions[v.region]! (address s v i) else none

private def finish (input : Slots) (mem : Memory) (publish : Value → Slots) : Option Value → Effect
  | some x => ⟨true, publish x, mem⟩
  | none => ⟨false, input, mem⟩

private theorem read_effect (view : readByteView input src = .ok v) (index : readArg input idx = .ok i) :
    runOp policy input m (.object (.read dst src idx s)) =
      .ok (finish input m (fun x => input.set! dst (some x)) (sample m s v i.toNat)) := by
  simp only [runOp, objectOp, view, index, bind, Except.bind, pure, Except.pure, sample, address]
  by_cases ok : i.toNat < v.length
  · simp only [ok, Nat.not_le.mpr ok, if_false, if_true]
    cases readObject s m.regions[v.region]! (v.start + i.toNat * s.layout.size) <;> rfl
  · simp [ok, Nat.le_of_not_gt ok, finish]

private theorem project_effect (view : readByteView input src = .ok v) (index : readArg input idx = .ok i) :
    runOp policy input m (.object (.project dst src idx pr)) =
      .ok (finish input m (fun _ => input.set! dst (some (.byteView (projection pr v i.toNat)))) (sample m pr.parent v i.toNat)) := by
  simp only [runOp, objectOp, view, index, bind, Except.bind, pure, Except.pure, sample, address]
  by_cases ok : i.toNat < v.length
  · simp only [ok, Nat.not_le.mpr ok, if_false, if_true]
    unfold invalid
    cases readObject pr.parent m.regions[v.region]! (v.start + i.toNat * pr.parent.layout.size) <;> rfl
  · simp [ok, Nat.le_of_not_gt ok, finish]

private theorem received (shape : aligned s) (backing : valid m (v.extent s.layout.size)) :
    finish input m publish (sample m s v i) = out ↔ Reading s m v i input publish out := by
  have hit (item : Value) : ValueAt s m v i item ↔ sample m s v i = some item := by
    unfold ValueAt sample
    split
    · rename_i inside
      simp only [inside, true_and, decode_iff shape (room backing inside)]
    · rename_i outside
      simp [outside]
  simp only [Reading, hit]
  cases sample m s v i <;> simp [finish, eq_comm]

theorem reading (shape : aligned s) (backing : valid m (v.extent s.layout.size))
    (view : readByteView input src = .ok v) (index : readArg input idx = .ok i) :
    runOp policy input m (.object (.read dst src idx s)) = .ok out ↔
      Reading s m v i.toNat input (fun x => input.set! dst (some x)) out := by
  rw [read_effect view index, Except.ok.injEq, received shape backing]

theorem projecting {pr : ObjectShape.Projection} (shape : aligned pr.parent) (backing : valid m (v.extent pr.parent.layout.size))
    (view : readByteView input src = .ok v) (index : readArg input idx = .ok i) :
    runOp policy input m (.object (.project dst src idx pr)) = .ok out ↔
      Reading pr.parent m v i.toNat input (fun _ => input.set! dst (some (.byteView (projection pr v i.toNat)))) out := by
  rw [project_effect view index, Except.ok.injEq, received shape backing]

/-- An in-range write to external storage updates the bytes of the supplied
    scalar members. Every other memory field and slot is retained. -/
def Writing (s : ObjectShape) (m : Memory) (v : ByteView) (i : Nat) (input : Slots) (item : Value) (out : Effect) :=
  if i < v.length ∧ v.external then
    ∃ result, Update Pattern s (address s v i) item m.regions[v.region]! result ∧
      out = ⟨true, input, {m with regions := v.region.set m.regions result}⟩
  else out = ⟨false, input, m⟩

theorem writing (shape : aligned s) (backing : valid m (v.extent s.layout.size))
    (view : readByteView input dst = .ok v) (index : readArg input idx = .ok i)
    (get : liveAt input src = .ok item) (source : Writable s item) :
    runOp policy input m (.object (.write dst idx src s)) = .ok out ↔ Writing s m v i.toNat input item out := by
  simp only [runOp, objectOp, view, index, get, bind, Except.bind, pure, Except.pure, Writing]
  by_cases ext : v.external
  · by_cases inside : i.toNat < v.length
    · simp only [inside,ext,and_self,Nat.not_le.mpr inside,decide_false,Bool.not_true,Bool.or_false,Bool.false_eq_true,↓reduceIte,
        Except.ok.injEq, ←encode_iff shape source (room backing inside)]
      simp [address,eq_comm]
    · simp [ext,inside,Nat.le_of_not_gt inside] <;> exact eq_comm
  · simp [ext] <;> exact eq_comm

theorem Writing.updated (ran : Writing s m v i input item out) (fit : i < v.length ∧ v.external) (has : v.region.valid m.regions) :
    Update Pattern s (address s v i) item m.regions[v.region]! out.mem.regions[v.region]! := by
  unfold Writing at ran
  rw [if_pos fit] at ran
  obtain ⟨_, write, rfl⟩ := ran
  simpa only [ByteRegion.set_self has fit.2] using write

theorem Writing.reload (ran : Writing s m v i input item out) (fit : i < v.length ∧ v.external) (has : v.region.valid m.regions) :
    readObject s out.mem.regions[v.region]! (address s v i) = normalize s item :=
  (ran.updated fit has).image.value

end Vive.Core.Reference.ObjectCodec
