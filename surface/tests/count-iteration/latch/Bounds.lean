import Init

namespace Vive.Surface

/-- A reached strict-bound unit latch stays inside the captured domain. -/
theorem unitLatchBound (index bound maximum : Nat)
    (header : index < bound) (captured : bound ≤ maximum) :
    index + 1 ≤ maximum :=
  Nat.le_trans (Nat.succ_le_of_lt header) captured

/-- The same construction cannot wrap the existing unsigned word carrier. -/
theorem unitLatchNoWrap (index bound maximum : Nat)
    (header : index < bound) (captured : bound ≤ maximum)
    (carrier : maximum < 2^64) : index + 1 < 2^64 :=
  Nat.lt_of_le_of_lt (unitLatchBound index bound maximum header captured) carrier

end Vive.Surface

#print axioms Vive.Surface.unitLatchBound
#print axioms Vive.Surface.unitLatchNoWrap
