import Std

namespace ViveProofs

/-- Mathematical value contracts, separate from a machine-width representation. -/
structure Domain where
  lower : Int
  upper : Int
  ordered : lower <= upper

def Domain.Contains (d : Domain) (value : Int) : Prop :=
  d.lower <= value ∧ value <= d.upper

instance (d : Domain) (value : Int) : Decidable (d.Contains value) :=
  inferInstanceAs (Decidable (d.lower <= value ∧ value <= d.upper))

def Domain.check (d : Domain) (value : Int) : Option Int :=
  if d.Contains value then some value else none

theorem check_accepts_iff (d : Domain) (value result : Int) :
    d.check value = some result ↔ d.Contains value ∧ result = value := by
  by_cases h : d.Contains value <;> simp [Domain.check, h, eq_comm]

theorem check_rejects_iff (d : Domain) (value : Int) :
    d.check value = none ↔ ¬ d.Contains value := by
  by_cases h : d.Contains value <;> simp [Domain.check, h]

def checkedAdd (d : Domain) (left right : Int) : Option Int :=
  d.check (left + right)

def checkedSub (d : Domain) (left right : Int) : Option Int :=
  d.check (left - right)

def checkedMul (d : Domain) (left right : Int) : Option Int :=
  d.check (left * right)

theorem checked_add_sound (d : Domain) (a b result : Int)
    (h : checkedAdd d a b = some result) : d.Contains result := by
  obtain ⟨within, equal⟩ := (check_accepts_iff d (a + b) result).mp h
  exact equal.symm ▸ within

theorem checked_sub_sound (d : Domain) (a b result : Int)
    (h : checkedSub d a b = some result) : d.Contains result := by
  obtain ⟨within, equal⟩ := (check_accepts_iff d (a - b) result).mp h
  exact equal.symm ▸ within

theorem checked_mul_sound (d : Domain) (a b result : Int)
    (h : checkedMul d a b = some result) : d.Contains result := by
  obtain ⟨within, equal⟩ := (check_accepts_iff d (a * b) result).mp h
  exact equal.symm ▸ within

/-- A later operation cannot erase a failure in an earlier operation. -/
theorem intermediate_trap_preserved (d : Domain) (a b : Int)
    (next : Int → Option Int) (h : ¬ d.Contains (a + b)) :
    (checkedAdd d a b).bind next = none := by
  simp [checkedAdd, Domain.check, h]

end ViveProofs
