import Vive.Core.ByteLayout
import Vive.Core.Reference.State

/-! Memory effects of byte and field writes. -/
namespace Vive.Core
open Reference

namespace CopyBytes

def writeBytes (data : ByteArray) (start : Nat) (byte : Nat → UInt8) : Nat → ByteArray
  | 0 => data
  | len+1 => (writeBytes data start byte len).set! (start + len) (byte len)

@[inline] private def writeFold (data : ByteArray) (start : Nat) (byte : Nat → UInt8) (n : Nat) :=
  n.fold (fun i _ bytes => bytes.set! (start + i) (byte i)) data

@[csimp] private theorem writeBytes_eq_fold : writeBytes = writeFold := by
  funext data start byte n
  unfold writeFold
  induction n <;> simp_all [writeBytes]

/-- Write a field's original source bytes in address order. -/
def copyField (src dst : ByteView) (m : Memory) (i width : Nat) : Memory :=
  let source := m.regions[src.region]!
  let data := writeBytes m.regions[dst.region]! (dst.start+i) (fun j => source[src.start+i+j]!) width
  {m with regions := dst.region.set m.regions data}

end CopyBytes

/-- A unique mutable backing can be edited without copying the other bytes. -/
@[simp] abbrev Reference.ByteRegion.modify (r : ByteRegion) (regions : Array ByteArray) (f : ByteArray → ByteArray) :=
  r.set regions (f regions[r]!)

@[inline] private def updateRegionInPlace (r : ByteRegion) (regions : Array ByteArray) (f : ByteArray → ByteArray) :=
  match r with
  | .stored i => regions.modify i f
  | .immutable _ => regions

@[csimp] private theorem modify_eq_inPlace : ByteRegion.modify = updateRegionInPlace := by
  funext r regions f
  cases r with
  | immutable _ => rfl
  | stored i =>
    change regions.set! i (f regions[i]!) = regions.modify i f
    by_cases h : i < regions.size <;> simp [Array.modify,Array.modifyM,Array.setIfInBounds,Id.run,getElem!_pos,h]

/-- Byte mutation of one complete, representable field in its original region. -/
def RepeatedStores.writeField (view : ByteView) (m : Memory) (i : Nat) (word : UInt64) (layout : ByteLayout) : Memory :=
  let byte := fun k => (word >>> (layout.shiftAt k).toUInt64).toUInt8
  {m with regions := view.region.modify m.regions (fun data =>
    CopyBytes.writeBytes data (view.start+i) byte layout.bytes)}

end Vive.Core
