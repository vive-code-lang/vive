-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Plain
import Vive.Core.Reference.Library.BufferRepeat.Zeroed

/-! Both linear filling and doubling an initialized prefix produce
    the same zero-filled sequence under one allocation request. -/
namespace Vive.Core.Reference.Library.ByteCopy

namespace Zero
open BufferRepeat (Zeroed)
def source (n : UInt64) (m : Memory) (policy : RunPolicy) : Request :=
  ⟨⟨0,0,n.toNat⟩,n.toNat_lt,m,policy⟩
private theorem out (r : Request) : Mode.zero.out r=BufferRepeat.full r.count (.octet 0) := by
  change Value.buffer r.len (pack (fun _ => 0) r.len)=_
  simp [zeros,BufferRepeat.full,BufferRepeat.buffer]
def repeated (c : Zeroed p q) : Adapter.Implementation (spec .zero) p q where
  cost := ⟨395,0⟩
  executes r := by
    have h := c.bounded (n:=r.count) (dst:=none) (m:=r.mem) (policy:=r.policy)
    rw [r.size] at h
    have eq : Mode.zero.result r=Reference.request r.policy r.mem r.len := rfl
    simp only [Adapter.Cost.bound,Nat.zero_mul,Nat.add_zero,Adapter.Call.runs,spec,eq,out]
    exact h
def read? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Adapter.Implementation (spec .zero) p q) :=
  if let some h := BufferRepeat.zeroed? p q then some (repeated h) else Plain.read? true p q
end Zero

end Vive.Core.Reference.Library.ByteCopy
