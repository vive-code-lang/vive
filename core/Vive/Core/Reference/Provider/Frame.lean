-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Range.Restoration
import Vive.Core.ReferenceFacts
import Vive.Core.Reference.Provider.ABI

namespace Vive.Core.Reference.Provider

/-- If the actual is repeated, its last formal determines its value.
    Unique ownership arguments have exactly one such position. -/
theorem resume_at (f : Machine.Frame) (args : List Nat) (parents : List (Nat × ByteView))
    (yes no : Nat) (out : Effect) {i j : Nat} (atArg : args[j]? = some i)
    (last : i ∉ args.drop (j+1)) (bound : i < f.slots.size) :
    (resume f args parents yes no out).slots[i]? = some (restoreParents parents out.slots)[j]! := by
  obtain ⟨inside,hit⟩ := List.getElem?_eq_some_iff.mp atArg
  have layout : args.take j ++ i :: args.drop (j+1) = args := by
    rw [← hit, ← List.drop_eq_getElem_cons inside,List.take_append_drop]
  have eq := Range.restore_last_actual (moveArgs f.slots args) (restoreParents parents out.slots)
    (args.take j) (args.drop (j+1)) i (by simpa only [moveArgs_size] using bound) last
  rw [layout] at eq
  simpa [resume,List.length_take,Nat.min_eq_left (Nat.le_of_lt inside)] using eq

theorem resume_unpassed (f : Machine.Frame) (args : List Nat) (parents : List (Nat × ByteView))
    (yes no : Nat) (out : Effect) (away : i ∉ args) :
    (resume f args parents yes no out).slots[i]? = f.slots[i]? :=
  Range.call_other _ _ _ _ away

theorem restored (parents : List (Nat × ByteView)) (s : Slots) (j : Nat)
    (inside : j < s.size)
    (prior : s[j]! = expected ∨ ∃ v, (j,v) ∈ parents)
    (agree : ∀ v, (j,v) ∈ parents → some (.byteView v) = expected) :
    (restoreParents parents s)[j]! = expected := by
  induction parents generalizing s with
  | nil => simpa [restoreParents] using prior
  | cons pair rest ih =>
    obtain ⟨k,v⟩ := pair
    apply ih (s.set! k (some (.byteView v))) (by simpa using inside) ?_ (fun _ h => agree _ (List.mem_cons_of_mem _ h))
    by_cases same : k = j
    · subst k
      left
      rw [CallInventory.value_eq_join]
      simpa [inside] using agree v (by simp)
    rcases prior with was | ⟨w,member⟩
    · left
      rw [CallInventory.value_eq_join,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne same]
      exact (CallInventory.value_eq_join _ _).symm.trans was
    · right
      exact ⟨w,(List.mem_cons.mp member).resolve_left (fun h => same (Prod.mk.inj h).1.symm)⟩

/-- Even a narrowed noescape argument resumes with the original parent
    descriptor. This applies to either ordinary status. -/
theorem resume_retained {f : Machine.Frame} {args : List Nat} {i j : Nat} {out : Effect}
    (prepared : prepareCall f.slots args windows = .ok (some (actual,parents)))
    (atArg : args[j]? = some i) (last : i ∉ args.drop (j+1)) (bound : i < f.slots.size)
    (inside : j < out.slots.size) (same : out.slots[j]! = actual[j]!) :
    (resume f args parents yes no out).slots[i]? = f.slots[i]? := by
  obtain ⟨came,agree⟩ := prepare_projection prepared (List.mem_zipIdx_iff_getElem?.mpr atArg)
  have prior : out.slots[j]! = f.slots[i]! ∨ ∃ v, (j,v) ∈ parents :=
    came.imp_left (fun h => by rw [same,CallInventory.value_eq_join,h]; rfl)
  rw [resume_at _ _ _ _ _ _ atArg last bound, restored _ _ _ inside prior agree]
  rw [getElem?_pos f.slots i bound,getElem!_pos f.slots i bound]

/-- Whole returns include fresh outputs and transferred owners. The
    provider supplies no extra writes into the suspended caller. -/
theorem resume_whole {f : Machine.Frame} {args : List Nat} {i j : Nat}
    (prepared : prepareCall f.slots args windows = .ok (some (actual,parents)))
    (atArg : args[j]? = some i) (last : i ∉ args.drop (j+1)) (bound : i < f.slots.size)
    (whole : ∀ w ∈ windows, w.position ≠ j) :
    (resume f args parents yes no out).slots[i]? = some out.slots[j]! := by
  rw [resume_at _ _ _ _ _ _ atArg last bound,CallInventory.value_eq_join,
      restoreParents_other _ _ (prepare_plain prepared whole).2,← CallInventory.value_eq_join]

end Vive.Core.Reference.Provider
