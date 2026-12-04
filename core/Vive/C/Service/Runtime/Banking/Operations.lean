-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Runtime.Banking.Source

/-!
# Interpreting the supplied reservation functions

Zeroed private rows receive consecutive identities. The pair
function gives both children the first value reserved for their
pair even across unrelated reservations.
-/
namespace Vive.C.Service.Runtime.Banking

open Banks (Pair Table)

theorem Certificate.first (cert : Certificate text mode) : cert.kernel.counter.initial = Banks.first := by
  rw [cert.shape]
  decide

theorem standard (pair : Pair) (next : UInt64) : Claim.standard.run pair next =
    ⟨(pair.claim next).1.first,(pair.claim next).1,(pair.claim next).2⟩ := by
  by_cases zero : pair.pending = 0 <;> simp [Claim.run,Claim.standard,Member.get,Member.set,Pair.claim,fetchAdd,zero]

theorem Certificate.pair (cert : Certificate text mode) (p : Pair) (next : UInt64) :
    cert.kernel.claim.run p next = ⟨(p.claim next).1.first,(p.claim next).1,(p.claim next).2⟩ := by
  rw [cert.shape]
  exact standard p next

def zero : Row := {bank := 0,word := some 0}

def Kernel.rows (k : Kernel) (n : Nat) (first : UInt64) :=
  k.init.init first (List.replicate n zero)

theorem Certificate.rows (cert : Certificate text mode) (n : Nat) (first : UInt64) :
    cert.kernel.rows n first = Banks.initial first n := by
  rw [cert.shape]
  simp only [Kernel.rows,Initializer.init,Kernel.standard,Nat.zero_le,if_true,Banks.initial]
  apply List.ext_getElem <;> simp [zero]

def Kernel.enter (k : Kernel) (args : Table) (count : Nat) (next : UInt64) :=
  let (base,z) := fetchAdd next count
  (args ++ k.rows count base,z)

theorem Certificate.enter (cert : Certificate text mode) (args : Table) (count : Nat) (next : UInt64) :
    cert.kernel.enter args count next = Banks.enter args count next := by
  simp only [Kernel.enter,fetchAdd,cert.rows,Banks.enter]

end Vive.C.Service.Runtime.Banking
