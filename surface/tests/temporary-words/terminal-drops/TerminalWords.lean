/- Caller-prefix proof contributed by Mogball; actual-word-drop composition by
   Shahzad's team. Apache-2.0 WITH LLVM-exception.
   This is not full-frame, equal-fuel, Python-emitter or native equivalence. -/
import Vive.Values.Reference.Machine

open Vive.Values Vive.Values.Reference
namespace TerminalWordReview

/-- Two callee frames present the same values in the formal prefix. -/
def Agree (n : Nat) (l r : Slots) : Prop := ∀ j, j < n → l[j]? = r[j]?

private theorem same_writes (sites : List (Nat × Nat)) (saved l r : Slots)
    (same : ∀ pair ∈ sites, l[pair.2]! = r[pair.2]!) :
    sites.foldl (fun (s : Slots) pair => s.set! pair.1 l[pair.2]!) saved =
    sites.foldl (fun (s : Slots) pair => s.set! pair.1 r[pair.2]!) saved := by
  induction sites generalizing saved with
  | nil => rfl
  | cons pair tail ih =>
    simp only [List.foldl_cons]
    rw [same pair (by simp)]
    exact ih _ (fun item h => same item (by simp [h]))

theorem restore_formals (saved l r : Slots) (args : List Nat) (same : Agree args.length l r) :
    restoreArgs saved args l = restoreArgs saved args r := by
  apply same_writes
  rintro ⟨ix, j⟩ member
  have inside : j < args.length := by simpa using (List.mem_zipIdx member).2.1
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, same j inside]

private theorem parents_agree (parents : List (Nat × ByteView)) (l r : Slots) (n : Nat)
    (sizes : l.size = r.size) (same : Agree n l r) :
    Agree n (restoreParents parents l) (restoreParents parents r) := by
  induction parents generalizing l r with
  | nil => exact same
  | cons a rest ih =>
    obtain ⟨k, view⟩ := a
    apply ih
    · simpa using sizes
    · intro j hj
      by_cases atSlot : k = j
      · subst k
        simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self, sizes]
      · simpa [Array.set!_eq_setIfInBounds, atSlot] using same j hj

/-- A windowed return also cannot leak the nonformal suffix into its caller. -/
theorem restored_caller (saved l r : Slots) (args : List Nat) (parents : List (Nat × ByteView))
    (sizes : l.size = r.size) (same : Agree args.length l r) :
    restoreArgs saved args (restoreParents parents l) =
    restoreArgs saved args (restoreParents parents r) :=
  restore_formals _ _ _ _ (parents_agree parents l r _ sizes same)

/-- A local outside the formal prefix cannot change any prefix observation. -/
theorem prefix_drop (slots : Slots) (localIndex count : Nat) (outside : count ≤ localIndex)
    (i : Nat) (formal : i < count) :
    (slots.set! localIndex none)[i]? = slots[i]? := by
  have distinct : localIndex ≠ i := by omega
  simp [Array.set!_eq_setIfInBounds, distinct]

/-- Actual drop of a live word changes only that slot, not memory. -/
theorem run_word_drop (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (localIndex : Nat) (word : UInt64)
    (selected : slots[localIndex]? = some (some (.word word))) :
    runOp policy slots mem (.drop localIndex) =
      .ok ⟨true, slots.set! localIndex none, mem⟩ := by
  simp [runOp, liveAt, selected, Bind.bind, Except.bind, Pure.pure, Except.pure, release]

/-- A live nonformal word can be cleared without changing the restored caller,
including restoration of saved byte-view parents. Full callee frames still differ. -/
theorem return_after_word_drop (saved : Slots) (args : List Nat)
    (parents : List (Nat × ByteView)) (returned : Slots) (localIndex : Nat)
    (outside : args.length ≤ localIndex) :
    restoreArgs saved args (restoreParents parents (returned.set! localIndex none)) =
      restoreArgs saved args (restoreParents parents returned) := by
  apply restored_caller
  · simp
  · intro j hj
    exact prefix_drop returned localIndex args.length outside j hj

#print axioms run_word_drop
#print axioms prefix_drop
#print axioms return_after_word_drop
#print axioms restore_formals
#print axioms restored_caller
end TerminalWordReview
