-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ObjectCodec.Scalar
import Vive.Core.Reference.Typing.Scalar
import ViveProofs.Arithmetic.Evaluation

/-! Refinements of the physical integer and Boolean constructors, at a source type with a representable interval. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

def refined : Ty → Bool
  | .integer _ | .boolean => true
  | _ => false

/-- An encoded mathematical integer in its declared interval, or
    an exact zero/one for Boolean values. -/
def Denotes : Ty → Value → Prop
  | .integer d, v => Representable d.storage → ∃ x, d.storage.contains x ∧ v = integerValue d.storage (intWord x)
  | .boolean, v => v = .word 0 ∨ v = .word 1
  | _, _ => True

theorem Denotes.plain (h : ¬refined t) : Denotes t v := by
  cases t <;> first | contradiction | trivial

theorem Denotes.integer (h : Denotes (.integer d) v) (domain : Representable d.storage) :
    ∃ x, d.storage.contains x ∧ ObjectCodec.Scalar (.integer d) v (intWord x) := by
  obtain ⟨x,ok,rfl⟩ := h domain
  have range := range_of_contains domain ok
  exact ⟨x,ok,.int rfl range.1 range.2 ok⟩

theorem Denotes.boolean (h : Denotes .boolean v) : ∃ w, w ≤ 1 ∧ ObjectCodec.Scalar .boolean v w := by
  rcases h with rfl|rfl <;> exact ⟨_,by decide,.boolean (by decide)⟩

private theorem present {s : Slots} {i : Nat} (got : s[i]! = some v) : liveAt s i = .ok v := by
  simp only [liveAt,←CallInventory.value_eq_join,got]

theorem slot_value {s : Slots} {i : Nat} (read : liveAt s i = .ok v) : s[i]! = some v := by
  simp only [liveAt,←CallInventory.value_eq_join] at read
  cases eq : s[i]! <;> rw [eq] at read <;> cases read; rfl

theorem read_carrier (carried : ObjectCodec.Carrier v w) (got : (s : Slots)[(i : Nat)]! = some v)
    (read : readInteger s (.reg i) = .ok n) : w = n := by
  cases carried <;> simp [readInteger,present got,bind,Except.bind,pure,Except.pure] at read
  all_goals first | contradiction | exact read

end ViveProofs.Execution.Domains
