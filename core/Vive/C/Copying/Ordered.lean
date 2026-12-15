-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Ordered.Parser
import Vive.C.Copying.Ordered.Schedule
import Vive.C.Copying.Parser
import Vive.Core.ByteRanges.View

/-! Invoke vv_copy_ordered under a supplied header. The helper reads
    the disjoint transfer library and ordered body from that
    header. Both ranges have the same size in one flat byte heap. -/
namespace Vive.C.Copying.Ordered

structure Arguments where
  src : UInt64
  dst : UInt64
  n : UInt64
  width : UInt64
  reverse : Bool
  deriving DecidableEq, Repr

def Arguments.region (a : Arguments) : Region := ⟨a.n.toNat,a.src.toNat,a.dst.toNat,a.reverse⟩
def Arguments.left (a : Arguments) : Core.ByteRanges.View := ⟨a.src,a.n,.read⟩
def Arguments.right (a : Arguments) : Core.ByteRanges.View := ⟨a.dst,a.n,.write⟩

def Checked (header : String) := Copying.Checked header ∧ parse header = some positions
instance : Decidable (Checked header) := by unfold Checked; infer_instance

def invoke (header : String) (a : Arguments) (heap : Bytes α) := do
  let copies ← Copying.read header
  let offsets ← parse header
  return execute copies (← schedule offsets a.region a.width.toNat) heap

end Vive.C.Copying.Ordered
