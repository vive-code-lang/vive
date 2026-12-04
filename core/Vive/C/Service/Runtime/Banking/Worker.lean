-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Banking.Operations
import Vive.C.Service.Body.Scheduling.Launch

/-!
# Reservation in the emitted worker scheduler

The parsed pair call and its saved result supply the same reserved
base and counter as the child activation. Direct entries consume
the current counter to initialize their fresh rows.
-/
namespace Vive.C.Service.Runtime.Banking

open Banks (Pair Table)
open Banks.Calling (Start)
open Body.Scheduling (reservation)

def Kernel.prepare (k : Kernel) (how : Start) (p : Pair) (next : UInt64) : Option UInt64 × Pair × UInt64 :=
  match how with
  | .direct => (none,p,next)
  | .claim =>
    let reply := k.claim.run p next
    (none,reply.pair,reply.next)
  | .reserved offset =>
    let reply := k.claim.run p next
    (some (reply.value + (offset.getD 0).toUInt64),reply.pair,reply.next)

theorem Certificate.reserved (cert : Certificate text mode) (how : Start) (p : Pair) (next : UInt64) :
    cert.kernel.prepare how p next = reservation how p next := by
  cases how <;> simp [Kernel.prepare,reservation,cert.pair]

theorem Certificate.again (cert : Certificate text mode) (p : Pair) (n later : UInt64) :
    let first := cert.kernel.claim.run p n
    cert.kernel.claim.run first.pair later = ⟨first.value,first.pair,later⟩ := by
  simp only [cert.pair,Banks.Pair.again]

end Vive.C.Service.Runtime.Banking
