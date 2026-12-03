-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Shared.Frame
import Vive.C.Scalar.Foreign.Stage

/-!
# Physical result stages of a scalar provider

The adapter gives the provider a fresh uint64_t object for each
output address. Position j in the external call identifies its
stage at frame.limit + j. The reply supplies the contents left by
the provider, possibly uninitialized. The selected C branch runs
its sequence of assignments in order, reading each stage and
writing through the corresponding formal pointer. The adapter
discards the stages on return.
-/
namespace Vive.C.Scalar.Shared.External
open Scalar.Foreign (Handler Reply Copies)

def word (value : Option UInt64) : Cell := ⟨.u64,value.map (fun x => (x.toNat : Int)),true⟩

def stages (f : Frame) (h : Handler) (r : Reply) (heap : Store) : Store := fun i =>
  if i < f.limit then heap i
  else
    let j := i - f.limit
    if h.operands[j]? = some none then some (word (r.get j)) else none

def load (f : Frame) (heap : Store) (j : Nat) := Scalar.Foreign.read heap (f.limit + j)

def writable (heap : Store) (i : Nat) := (heap i).any (fun c => c.writable && c.ty == .u64)

def assign (heap : Store) (i : Nat) (value : Option UInt64) : Option Store :=
  if writable heap i then value.map (fun x => put heap i (word (some x))) else none

def scatter (dest : Nat → Nat) (src : Store → Nat → Option UInt64) (heap : Store) : Copies → Option Store
  | [] => some heap
  | (i,j) :: next => do scatter dest src (← assign heap (dest i) (src heap j)) next

def publish (f : Frame) (h : Handler) (r : Reply) (heap : Store) : Option Store :=
  (scatter f.slot (load f) (stages f h r heap) (h.writes r.ok)).map f.release

end Vive.C.Scalar.Shared.External
