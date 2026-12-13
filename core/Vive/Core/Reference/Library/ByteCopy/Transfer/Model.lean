-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyMemory
import Vive.Core.Reference.Library.Bytes.Model
import Vive.Core.Reference.Library.Adapter.Cases
import Vive.Core.Reference.Library.Call

/-! The destination can share a memory region with the source if
    the views are disjoint. A short destination refuses without writes. -/
namespace Vive.Core.Reference.Library.ByteCopy.Transfer
open Machine
open CopyBytes

structure Request where
  src : ByteView
  dst : ByteView
  source : Bytes.sized src
  target : Bytes.sized dst
  mem : Memory
  policy : RunPolicy := {}
  readable : Backed mem src
  live : Backed mem dst
  writable : dst.external
  apart : Separated src dst

namespace Request
variable (r : Request)
abbrev n := r.src.length
abbrev size := r.dst.length
def ok := decide (r.n ≤ r.size)
def args (count : Option Value) : Slots := #[Bytes.view r.src,Bytes.view r.dst,count]
def copied (n : Nat) := copyField r.src r.dst r.mem 0 n
def spec : Adapter.Call :=
  ⟨r.args none,r.mem,r.policy,if r.ok then r.n else 0,r.ok,r.args (if r.ok then word r.n.toUInt64 else none),
    if r.ok then r.copied r.n else r.mem⟩
@[simp] theorem empty : r.copied 0 = r.mem := copy_empty
theorem next (ok : r.ok) (inside : i<r.n) :
    copyField r.src r.dst (r.copied i) i 1 = r.copied (i+1) := by
  have room := of_decide_eq_true ok
  have fit : 0+i+1 ≤ r.n := by omega
  simpa only [Nat.zero_add,copied] using copy_append r.readable r.live r.apart fit (Nat.le_trans fit room)

end Request
end Vive.Core.Reference.Library.ByteCopy.Transfer
