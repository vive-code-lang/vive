-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result

/-! Successful return of an IO action and its exact earlier component results. -/
namespace ViveProofs.Diagnostics.Editor
open Vive.Core

/-- The logical IO action returned a value between these two states.
    File reads and protocol writes remain external operations. -/
def Returned (action : IO α) (initial : IO.RealWorld) (result : α) (final_ : IO.RealWorld) :=
  action initial = .ok result final_

namespace Returned

@[simp] theorem proceed (v : α) (f : α → IO β) : (pure v >>= f) = f v := rfl

@[simp] theorem abort (e : IO.Error) (f : α → IO β) : ((throw e : IO α) >>= f) = throw e := rfl

theorem then_ {get : IO α} {next : α → IO β} :
    Returned (get >>= next) start value stop ↔ ∃ x middle, Returned get start x middle ∧ Returned (next x) middle value stop := by
  change EStateM.bind get next start = .ok value stop ↔ _
  cases h : get start <;> simp [Returned,h,EStateM.bind,and_assoc,exists_and_left]

@[simp] theorem given {x : α} : Returned (pure x) start value stop ↔ x = value ∧ start = stop := by
  change EStateM.Result.ok x start = .ok value stop ↔ _
  simp

@[simp] theorem lifted {e : Except String α} : Returned (IO.ofExcept e) start value stop ↔ e = .ok value ∧ start = stop := by
  cases e with
  | ok x => exact given.trans (by simp)
  | error e => constructor <;> intro bad
               · contradiction
               · cases bad.1

theorem before {input : Except String α} {next : α → IO β} :
    Returned (IO.ofExcept input >>= next) start value stop ↔
      ∃ x, input = .ok x ∧ Returned (next x) start value stop := by
  simp [then_,lifted,and_assoc]

theorem impossible {e : IO.Error} : ¬ Returned (throw e) start value stop := by intro bad; contradiction

end Returned

end ViveProofs.Diagnostics.Editor
