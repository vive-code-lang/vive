-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core

@[inline] private def shiftPowers : NatPow Int :=
  ⟨fun a n => if a = 2 then (1 <<< n : Nat) else Int.pow a n⟩

/-- `Int.pow` multiplies once per exponent step. The Core and C integer
    models use this equality locally to compile powers of two as shifts. -/
theorem shiftPowers_eq : Int.instNatPow = shiftPowers := by
  apply congrArg NatPow.mk
  funext a n
  split
  · subst a
    rw [Nat.shiftLeft_eq,Nat.one_mul,Int.natCast_pow]
    rfl
  · rfl

end Vive.Core
