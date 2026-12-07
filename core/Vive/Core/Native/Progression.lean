-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

/-! A literal column may be an arithmetic progression modulo 2^64. -/
namespace Vive.Core.Native

structure Progression where
  first : UInt64
  step : UInt64

namespace Progression

def value (p : Progression) (i : UInt64) := p.first + p.step * i

private def agrees (p : Progression) (words : Array UInt64) : (n : Nat) → n ≤ words.size → Bool
  | 0, _ => true
  | i+1, h => words[i] == p.value i.toUInt64 && agrees p words i (by omega)

def infer? (words : Array UInt64) : Option Progression := do
  let first ← words[0]?
  let p := { first, step := words[1]?.getD first - first : Progression }
  if p.agrees words words.size (Nat.le_refl _) then some p else none

private theorem agrees_at (checked : agrees p words n h) (index : i < n) :
    words[i]'(Nat.lt_of_lt_of_le index h) = p.value i.toUInt64 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [agrees, Bool.and_eq_true, beq_iff_eq] at checked
    rcases Nat.lt_succ_iff_lt_or_eq.mp index with lt | rfl
    · exact ih checked.2 lt
    · exact checked.1

theorem at_index (accepted : infer? words = some p) (index : words[i.toNat]? = some v) :
    p.value i = v := by
  obtain ⟨bound,hit⟩ := Array.getElem?_eq_some_iff.mp index
  simp only [infer?,Option.bind_eq_bind,Option.bind_eq_some] at accepted
  obtain ⟨first,_,accepted⟩ := accepted
  split at accepted
  · rename_i all_
    cases Option.some.inj accepted
    have same := agrees_at all_ bound
    rw [hit,show i.toNat.toUInt64 = i from UInt64.ofNat_toNat] at same
    exact same.symm
  · contradiction

end Progression
end Vive.Core.Native
