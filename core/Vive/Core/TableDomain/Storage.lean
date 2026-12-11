-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

namespace Vive.Core.TableDomain

/-- Cover the argument's physical unsigned storage, including values
    that a host may supply outside a narrower declared refinement. -/
def coversStorage (ty : Ty) (count : Nat) : Bool :=
  ty.intDomain?.any fun d => !d.rep.signed && 2 ^ d.rep.bits ≤ count

theorem coversStorage_bound (covered : coversStorage ty count) (domain : ty.intDomain? = some d)
    (key : BitVec d.rep.bits) : d.rep.signed = false ∧ key.toNat < count := by
  simp [coversStorage,domain] at covered
  exact ⟨covered.1,Nat.lt_of_lt_of_le key.isLt covered.2⟩

end Vive.Core.TableDomain
