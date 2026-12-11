-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Except

namespace ViveProofs

/-- A validation loop that can only continue or fail covers every item. -/
theorem except_forIn_ok_iff {step : α → Unit → Except ε (ForInStep Unit)} {p : α → Prop}
    (each : ∀ a r, step a () = .ok r ↔ p a ∧ r = .yield ()) (xs : List α) :
    forIn xs () step = .ok () ↔ ∀ a ∈ xs, p a := by
  induction xs with
  | nil => simp [pure,Except.pure]
  | cons a rest ih =>
    rw [List.forIn_cons,except_bind_ok_iff]
    simp [each,and_assoc,exists_and_left,ih]

theorem except_forIn_result {step : α → Unit → Except ε (ForInStep Unit)} {p : α → Prop}
    (each : ∀ a r, step a () = .ok r ↔ p a ∧ r = .yield ()) (xs : List α) (value : β) :
    (do forIn xs () step; pure value) = .ok out ↔ (∀ a ∈ xs, p a) ∧ out = value := by
  rw [except_bind_ok_iff]
  constructor
  · rintro ⟨⟨⟩,all,done⟩
    exact ⟨(except_forIn_ok_iff each _).mp all,(Except.ok.inj done).symm⟩
  · rintro ⟨all,rfl⟩
    exact ⟨(),(except_forIn_ok_iff each _).mpr all,rfl⟩

end ViveProofs
