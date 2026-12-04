-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Service.Body.Scheduling.Solo.Launch

/-!
# Public results of solo prefixes under independent creation

Every turn strictly before the last has the same full state. A
scope opened on the last turn of the solo budget can vary in its
startup path but cannot yet have issued a worker result.
-/
namespace Vive.C.Service.Body.Scheduling

namespace Solo

variable {defs : Definitions} {pick : Nat → Nat × Bool} {g : Granularity} {cfg : Vive.Runtime.Service.RunOptions}

private theorem base {s : State} (alone : s.1.Alone) :
    (soloAt g defs).next i s = (stock defs).next i s := by
  obtain ⟨task,w⟩ := s
  cases task <;> first | rfl | contradiction

theorem states (hit : (soloAt g defs).walk cfg i n s = some t) :
    ∃ z, (driver defs pick g).walk cfg i n s = some z ∧ (t = z ∨ Open t z) := by
  induction n generalizing s i with
  | zero => exact ⟨t,hit,.inl rfl⟩
  | succ n ih =>
    cases s with
    | none => cases hit
    | some x =>
      have alone := new_scope hit
      by_cases stop_ : x.1.stopped
      · have left : (soloAt g defs).next i x = none := by rw [base alone]; simp [stock,driver,stop_]
        have right : (driver defs pick g).next i x = none := by simp [driver,stop_]
        simp only [Driver.walk,left] at hit
        exact ⟨t,by simpa only [Driver.walk,right] using hit,.inl rfl⟩
      · have left : (soloAt g defs).next i x = some (step defs i true x) := by rw [base alone]; simp [stock,driver,stop_]
        have right : (driver defs pick g).next i x = some (step defs (pick i).1 (pick i).2 x) := by simp [driver,stop_]
        simp only [Driver.walk,left] at hit
        simp only [Driver.walk,right]
        rcases turn (defs := defs) (cfg := cfg) (i := i) (j := (pick i).1) (b := (pick i).2) alone with same|⟨u,v,l,r,opened⟩
        · rw [←same]
          exact ih hit
        · rw [l] at hit
          rw [r]
          cases n with
          | zero => cases hit; exact ⟨_,rfl,.inr opened⟩
          | succ k => exact (opened.1 (new_scope hit)).elim

theorem result_eq (hit : (soloAt g defs).walk cfg i n s = some t) :
    ∃ z, (driver defs pick g).walk cfg i n s = some z ∧ ∀ size, result size t = result size z := by
  obtain ⟨z,ran,eq|open_⟩ := states hit
  · exact ⟨z,ran,fun _ => congrArg (result _) eq⟩
  · exact ⟨z,ran,open_.2⟩
end Solo

end Vive.C.Service.Body.Scheduling
