-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Values
import Vive.C.Views.Lanes.Window

/-! Each lane loop has a full-group threshold, a partial-sum
    limit, or one uncapped batch. Reduction arithmetic follows
    the declared width of the partial and the 64-bit final store. -/
namespace Vive.C.Views.Lanes

inductive Batch where
  | full (width : Nat)
  | probe (width : Nat)
  | capped (ceiling : Nat)
  | all
  deriving DecidableEq, Repr

def Batch.size (p : Batch) (n : Nat) : Nat := match p with
  | .full k | .probe k => k
  | .capped k => min n k
  | .all => n

def Batch.once (b : Batch) := b matches .probe _

def Batch.within (p : Batch) (bound : Nat) : Bool := match p with
  | .full k | .probe k | .capped k => k * 255 < bound
  | .all => false

inductive Method where
  | xor8
  | add16
  | add32
  | add64
  deriving DecidableEq, Repr

def Method.op : Method → Scalar.Binary
  | .xor8 => .xor
  | _ => .add

def Method.fits (op : Method) (b : Batch) : Bool := match op with
  | .add16 => b.within (2^16)
  | .add32 => b.within (2^32)
  | _ => true

def Method.combine : Method → UInt64 → UInt64 → UInt64
  | .xor8 => (· ^^^ ·)
  | _ => (· + ·)

abbrev octet := Scalar.CType.fixed ⟨false,.u8⟩

def Method.type : Method → Scalar.CType
  | .xor8 => octet
  | .add16 => .fixed ⟨false,.u16⟩
  | .add32 => .fixed ⟨false,.u32⟩
  | .add64 => .u64

/-- Evaluate `part = part op lv0` with the target's promotions
    and assignment conversion after each individual lane. -/
def Method.step (op : Method) (z : UInt64) (x : UInt8) : Option UInt64 := do
  let r ← Scalar.binary op.op ⟨op.type,z.toNat⟩ ⟨octet,x.toNat⟩
  return (op.type.convert r.val).toNat.toUInt64

def Method.subtotal (op : Method) (xs : List UInt8) := xs.foldlM op.step 0

end Vive.C.Views.Lanes
