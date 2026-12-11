-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.ReturnInventory
import Vive.Core.Reference.Typing.Loans.Calls
import Vive.Core.Typing.Delta.Calls
import Vive.Core.Range.Restoration

/-! The same final actual position supplies a capture to the
    caller's logical frame and a value to its physical slot.
    This applies even with repeated actual arguments. -/
namespace Vive.Core.Reference.Typed.Loans
open Typing
variable {g : Env} {f : Frame} {s values : Slots} {i : Nat} {xs : List Nat}

private theorem last (mem : i ∈ xs) : ∃ a b, xs = a ++ i :: b ∧ i ∉ b := by
  induction xs with
  | nil => contradiction
  | cons h tail ih =>
    by_cases later : i ∈ tail
    · obtain ⟨a,b,rfl,end_⟩ := ih later
      exact ⟨h::a,b,rfl,end_⟩
    · have eq := (List.mem_cons.mp mem).resolve_right later
      exact ⟨[],tail,by rw [eq]; rfl,later⟩

private theorem size {f : Frame} : (captureStep g d xs ok f pair).size = f.size := by
  unfold captureStep
  cases capture g d xs pair.1 pair.2 ok <;> simp

private theorem skipped (args : List Nat) (slots : List Slot) (free : i ∉ args) :
    ((args.zip slots).foldl (captureStep g d xs ok) f)[i]? = f[i]? := by
  induction args generalizing slots f with
  | nil => rfl
  | cons j tail ih =>
    cases slots with
    | nil => rfl
    | cons a slots =>
      have diff : j ≠ i := fun h => free (h ▸ .head _)
      have outside : i ∉ tail := fun h => free (.tail _ h)
      rw [List.zip_cons_cons,List.foldl_cons,ih _ outside,captureStep]
      cases capture g d xs j a ok <;> simp [diff]

private theorem changed (front tail : List Nat) (slots : List Slot)
    (formal : slots[front.length]? = some dst) (bound : i < f.size)
    (end_ : i ∉ tail) (made : capture g d xs i dst ok = some v) :
    (((front ++ i :: tail).zip slots).foldl (captureStep g d xs ok) f)[i]? = some v := by
  induction front generalizing slots f with
  | nil =>
    cases slots with
    | nil => contradiction
    | cons a slots =>
      cases Option.some.inj formal
      rw [List.nil_append,List.zip_cons_cons,List.foldl_cons,skipped _ _ end_,captureStep,made]
      simp [bound]
  | cons j front ih =>
    cases slots with
    | nil => simp at formal
    | cons a slots => exact ih slots formal (by rwa [size])

theorem call_skipped (callee : g.callee name = some d) (free : i ∉ xs) :
    (result g f (.call name ts xs ws) ok)[i]? = f[i]? ∧
      (restoreArgs (moveArgs s xs) xs values)[i]? = s[i]? := by
  rw [result_call callee,callFrame_eq,ReturnInventory.restore_moved]
  exact ⟨skipped xs d.args free,Range.restore_unpassed _ _ _ _ free⟩

theorem call_position (callee : g.callee name = some d) (len : xs.length = d.args.length)
    (present : i ∈ xs) (bound : i < f.size) (aligned : s.size = f.size) :
    ∃ (k : Nat) (dst : Slot), xs[k]? = some i ∧ d.args[k]? = some dst ∧
      (∀ v, capture g d xs i dst ok = some v → (result g f (.call name ts xs ws) ok)[i]? = some v) ∧
      (restoreArgs (moveArgs s xs) xs values)[i]! = values[k]! := by
  obtain ⟨front,tail,rfl,free⟩ := last present
  have arg : (front ++ i :: tail)[front.length]? = some i := by simp
  have fits : front.length < d.args.length := len ▸ (List.getElem?_eq_some_iff.mp arg).1
  have slot := getElem?_pos d.args front.length fits
  refine ⟨front.length,_,arg,slot,?_,?_⟩
  · intro v cap
    rw [result_call callee,callFrame_eq]
    exact changed front tail d.args slot bound free cap
  rw [ReturnInventory.restore_moved,CallInventory.value_eq_join,
    Range.restore_last_actual _ _ _ _ _ (aligned.symm ▸ bound) free]
  rfl

end Vive.Core.Reference.Typed.Loans
