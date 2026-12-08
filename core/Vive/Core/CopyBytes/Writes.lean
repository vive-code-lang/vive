import Vive.Core.Reference.Operations
import Vive.Core.Reference.ByteRegion

/-! Memory effects of byte and field writes. -/
namespace Vive.Core.CopyBytes
open Reference

def writeBytes (data : ByteArray) (start : Nat) (byte : Nat → UInt8) : Nat → ByteArray
  | 0 => data
  | len+1 => (writeBytes data start byte len).set! (start + len) (byte len)

/-- Write a field's original source bytes in address order. -/
def copyField (src dst : ByteView) (m : Memory) (i width : Nat) : Memory :=
  let source := m.regions[src.region]!
  let data := writeBytes m.regions[dst.region]! (dst.start+i) (fun j => source[src.start+i+j]!) width
  {m with regions := dst.region.set m.regions data}

end Vive.Core.CopyBytes
