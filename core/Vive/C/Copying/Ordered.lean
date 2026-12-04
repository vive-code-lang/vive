-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Copying.Ordered.Parser
import Vive.C.Copying.Ordered.Schedule
import Vive.C.Copying.Parser
import Vive.C.Views.Runtime.Expected

/-! Invoke vv_copy_ordered under a supplied header. The helper reads
    the overlap test, disjoint transfer library and ordered body
    from that header. Both regions share one flat byte heap. -/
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

structure Runtime where
  copies : Library
  overlap : Views.Runtime.Body
  offsets : Offsets
  deriving DecidableEq

def library (clang : Bool) (header : String) : Option Runtime := do
  return ⟨← Copying.read header,(← Views.Runtime.Parser.library clang header).overlap,← parse header⟩

def reference (clang : Bool) : Runtime := ⟨expected,Views.Runtime.Expected.overlap clang,positions⟩

def Checked (clang : Bool) (header : String) := library clang header = some (reference clang)
instance : Decidable (Checked clang header) := by unfold Checked; infer_instance

def Runtime.calls (l : Runtime) (helpers : Scalar.Helpers) (a : Arguments) :=
  let overlap := (l.overlap.eval helpers (Views.Runtime.pair a.right a.left)).map Prod.fst
  schedule l.offsets a.region a.width.toNat overlap

def invoke (header : String) (clang : Bool) (helpers : Scalar.Helpers) (a : Arguments) (heap : Bytes α) := do
  let l ← library clang header
  return execute l.copies (← l.calls helpers a) heap

end Vive.C.Copying.Ordered
