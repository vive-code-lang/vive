import Vive.Values.Reference.Operations

namespace Vive.Std.SparseCount
open Vive.Values Vive.Values.Reference

def residents (cells : Array (Option α)) : Nat := (cells.toList.filterMap id).length

private def weight : Option α → Nat
  | none => 0
  | some _ => 1

private theorem edit_list (xs : List (Option α)) (i : Nat) (old new : Option α)
    (hit : xs[i]? = some old) :
    ((xs.set i new).filterMap id).length + weight old = (xs.filterMap id).length + weight new := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons head tail ih =>
    cases i with
    | zero =>
      have eq : head = old := by simpa using hit
      subst old
      cases head <;> cases new <;> simp [weight, List.set] <;> omega
    | succ i =>
      have h := ih i (by simpa using hit)
      cases head <;> simp [List.set] at h ⊢ <;> omega

private theorem edit (cells : Array (Option α)) (i : Nat) (old new : Option α)
    (hit : cells[i]? = some old) :
    residents (cells.set! i new) + weight old = residents cells + weight new := by
  simpa [residents] using edit_list cells.toList i old new (by simpa using hit)

theorem initialized (cap : Nat) : residents (Array.replicate cap (none : Option α)) = 0 := by
  simp [residents, List.filterMap_replicate]

theorem grown (cells : Array (Option α)) (cap : Nat) :
    residents (IndexedBuffer.extend cells cap none) = residents cells := by
  simp [residents, IndexedBuffer.extend, List.filterMap_replicate]

private theorem placed (cells : Array (Option α)) (i : Nat) (item : α)
    (empty : cells[i]? = some none) :
    residents (cells.set! i (some item)) = residents cells + 1 := by
  simpa [weight] using edit cells i none (some item) empty

private theorem removed (cells : Array (Option α)) (i : Nat) (item : α)
    (found : cells[i]? = some (some item)) :
    residents (cells.set! i none) + 1 = residents cells := by
  simpa [weight] using edit cells i (some item) none found

theorem put (cells : Array (Option Value)) (i : UInt64) (item : Value)
    (counted : n = residents cells) (empty : cells[i.toNat]? = some none) :
    ∃ after, runOp policy #[some (.indexed n cells), some item] mem (.sput 0 (.lit i) 1) =
      .ok ⟨true, #[some (.indexed (n+1) after), none], mem⟩ ∧ n+1 = residents after := by
  refine ⟨cells.set! i.toNat (some item), ?_, ?_⟩
  · simp [runOp, readIndexed, liveAt, readArg, empty, bind, Except.bind, pure, Except.pure]
  · rw [placed _ _ _ empty, counted]

theorem take (cells : Array (Option Value)) (i : UInt64) (item : Value)
    (counted : n = residents cells) (found : cells[i.toNat]? = some (some item)) :
    ∃ after, runOp policy #[some (.indexed n cells), none] mem (.stake 0 (.lit i) 1) =
      .ok ⟨true, #[some (.indexed (n-1) after), some item], mem⟩ ∧ n-1 = residents after := by
  refine ⟨cells.set! i.toNat none, ?_, ?_⟩
  · simp [runOp, readIndexed, liveAt, readArg, found, bind, Except.bind, pure, Except.pure]
  · have h := removed _ _ _ found
    omega

theorem move_between (src dst : Array (Option Value)) (i j : UInt64) (item : Value)
    (c₁ : n = residents src) (c₂ : m = residents dst)
    (found : src[i.toNat]? = some (some item)) (empty : dst[j.toNat]? = some none) :
    ∃ s d, runOp policy #[some (.indexed n src), some (.indexed m dst)] mem (.smove 0 (.lit i) 1 (.lit j)) =
      .ok ⟨true, #[some (.indexed (n-1) s), some (.indexed (m+1) d)], mem⟩ ∧
        n-1 = residents s ∧ m+1 = residents d := by
  refine ⟨src.set! i.toNat none, dst.set! j.toNat (some item), ?_, ?_, ?_⟩
  · simp [runOp, readIndexed, liveAt, readArg, found, empty, bind, Except.bind, pure, Except.pure]
  · have h := removed _ _ _ found
    omega
  · rw [placed _ _ _ empty, c₂]

theorem move_within (cells : Array (Option Value)) (i j : UInt64) (item : Value)
    (counted : n = residents cells)
    (found : cells[i.toNat]? = some (some item)) (empty : cells[j.toNat]? = some none) :
    ∃ after, runOp policy #[some (.indexed n cells)] mem (.smove 0 (.lit i) 0 (.lit j)) =
      .ok ⟨true, #[some (.indexed n after)], mem⟩ ∧ n = residents after := by
  refine ⟨(cells.set! i.toNat none).set! j.toNat (some item), ?_, ?_⟩
  · simp [runOp, readIndexed, liveAt, readArg, found, empty, bind, Except.bind, pure, Except.pure]
  · have ne : i.toNat ≠ j.toNat := by
      intro eq
      rw [eq, empty] at found
      simp at found
    have still : (cells.set! i.toNat none)[j.toNat]? = some none := by
      simpa [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne ne] using empty
    have h := removed _ _ _ found
    rw [placed _ _ _ still]
    omega

#print axioms initialized
#print axioms grown
#print axioms put
#print axioms take
#print axioms move_between
#print axioms move_within
end Vive.Std.SparseCount
