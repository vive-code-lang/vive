import Vive.Core.ByteLayout
import Vive.Core.Reference.State

/-! Memory effects of byte and field writes. -/
namespace Vive.Core
open Reference

namespace CopyBytes

def writeBytes (data : ByteArray) (start : Nat) (byte : Nat → UInt8) : Nat → ByteArray
  | 0 => data
  | len+1 => (writeBytes data start byte len).set! (start + len) (byte len)

/-- Write a field's original source bytes in address order. -/
def copyField (src dst : ByteView) (m : Memory) (i width : Nat) : Memory :=
  let source := m.regions[src.region]!
  let data := writeBytes m.regions[dst.region]! (dst.start+i) (fun j => source[src.start+i+j]!) width
  {m with regions := dst.region.set m.regions data}

end CopyBytes

/-- Byte mutation of one complete, representable field in its original region. -/
def RepeatedStores.writeField (view : ByteView) (m : Memory) (i : Nat) (word : UInt64) (layout : ByteLayout) : Memory :=
  let bytes := CopyBytes.writeBytes m.regions[view.region]! (view.start+i)
    (fun k => (word >>> (layout.shiftAt k).toUInt64).toUInt8) layout.bytes
  {m with regions := view.region.set m.regions bytes}

end Vive.Core
