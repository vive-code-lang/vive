-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Core

abbrev Result := Except String

namespace Result

theorem toOption_ok {r : Except ε α} : r.toOption = some x ↔ r = .ok x := by
  cases r <;> simp [Except.toOption]

theorem bind_ok {action : Result α} {next : α → Result β} (done : (action >>= next) = .ok out) :
    ∃ value, action = .ok value ∧ next value = .ok out := by
  cases action with
  | error => contradiction
  | ok value => exact ⟨value,rfl,done⟩

/-- A successful computation establishes its postcondition. -/
@[irreducible] def Ensures (post : α → Prop) (action : Result α) : Prop :=
  ∀ out, action = .ok out → post out

theorem ensures_bind {action : Result α} {next : α → Result β} :
    Ensures post (action >>= next) ↔ ∀ value, action = .ok value → Ensures post (next value) := by
  cases action <;> simp [Ensures,bind,Except.bind]

theorem ensures_pure {post : α → Prop} (value : α) : Ensures post (pure value) ↔ post value := by simp [Ensures,pure,Except.pure]
theorem ensures_throw {post : α → Prop} (msg : String) : Ensures post (throw msg : Result α) := by simp [Ensures,throw]

end Result
end Vive.Core
