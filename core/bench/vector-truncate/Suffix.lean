import Vive.Values.Compaction
import Vive.Values.Reference.Operations

namespace Vive.Std.VectorSuffix
open Vive.Values Vive.Values.Reference

/-- Consume the unread owners through the same front step as the library,
    then close the cursor. The list records the order of disposal. -/
private def drain (cursor : Compaction α) : Nat → Option (List α × Array α)
  | 0 => cursor.close.map (fun kept => ([], kept))
  | n + 1 => do
    let (item, next) ← cursor.next
    let (tail, kept) ← drain next n
    return (item :: tail, kept)

private theorem drain_unread (kept : Array α) (holes : Nat) (suffix : List α) :
    drain ⟨kept, holes, suffix⟩ suffix.length = some (suffix, kept) := by
  induction suffix generalizing holes with
  | nil => simp [drain, Compaction.close, Compaction.finish, Compaction.contents]
  | cons item rest step => simp [drain, Compaction.next, step]

/-- Dropping every unread element in order returns exactly the kept prefix. -/
theorem truncate_prefix (cells : Array α) (atIndex : Nat) :
    let cursor := Compaction.startAt cells atIndex
    drain cursor cursor.unread.length =
      some (cells.toList.drop atIndex, (cells.toList.take atIndex).toArray) := by
  simpa [Compaction.startAt] using drain_unread (cells.toList.take atIndex).toArray 0 (cells.toList.drop atIndex)

/-- The Reference step transfers the actual first unread value to the output
    slot. Dropping that output alone leaves the cursor and other owners live. -/
theorem next_then_drop (cap holes : Nat) (kept : Array Value) (item : Value)
    (rest : List Value) (mem : Memory) :
    let before : Slots := #[some (.compact cap ⟨kept, holes, item :: rest⟩), none]
    let advanced : Value := .compact cap ⟨kept, holes + 1, rest⟩
    runOp policy before mem (.compactNext 0 1) = .ok ⟨true, #[some advanced, some item], mem⟩ ∧
    runOp policy #[some advanced, some item] mem (.drop 1) =
      .ok ⟨true, #[some advanced, none], release item mem⟩ := by
  exact ⟨rfl, rfl⟩

/-- The actual Reference close recovers the original capacity and memory
    after the last unread owner has been transferred. -/
theorem close_keeps_capacity (cap holes : Nat) (kept : Array Value) (mem : Memory) :
    runOp policy #[some (.compact cap ⟨kept, holes, ([] : List Value)⟩), none] mem (.compactClose 1 0) =
      .ok ⟨true, #[none, some (.buffer cap kept)], mem⟩ := by
  have close : (Compaction.mk kept holes ([] : List Value)).close = some kept := by
    simp [Compaction.close, Compaction.finish, Compaction.contents]
  change (do
    let some cells := (Compaction.mk kept holes ([] : List Value)).close |
      pure ⟨false, #[some (.compact cap ⟨kept, holes, ([] : List Value)⟩), none], mem⟩
    pure ⟨true, (#[some (.compact cap ⟨kept, holes, ([] : List Value)⟩), none].set! 0 none).set! 1
      (some (.buffer cap cells)), mem⟩ : Result Effect) = _
  rw [close]
  rfl

end Vive.Std.VectorSuffix
