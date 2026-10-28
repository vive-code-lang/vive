import Vive.Values.Reference.Operations

namespace Vive.Std.HashSetReplace
open Vive.Values Vive.Values.Reference

/-- The two checked instructions in a hit retain the occupied index, preserve
    allocator memory, and leave the original resident in the output slot. -/
def replaceCell (policy : RunPolicy) (mem : Memory) (slots : Slots) (index : UInt64) : Result Effect := do
  let first ← runOp policy slots mem (.stake 0 (.lit index) 1)
  if !first.ok then return first
  runOp policy first.slots first.mem (.sput 0 (.lit index) 2)

theorem replace_occupied (cells : Array (Option Value)) (remaining : Nat) (index : UInt64)
    (old incoming : Value) (occupied : cells[index.toNat]? = some (some old)) :
    replaceCell policy mem #[some (.indexed (remaining+1) cells), none, some incoming] index =
      .ok ⟨true, #[some (.indexed (remaining+1) ((cells.set! index.toNat none).set! index.toNat (some incoming))),
        some old, none], mem⟩ := by
  have bounds : index.toNat < cells.size := by
    by_cases inside : index.toNat < cells.size
    · exact inside
    · rw [getElem?_neg cells index.toNat inside] at occupied
      contradiction
  have vacant : (cells.set! index.toNat none)[index.toNat]? = some none := by
    simp [Array.set!_eq_setIfInBounds, bounds]
  simp [replaceCell, runOp, readIndexed, liveAt, readArg, occupied, vacant,
    bind, Except.bind, pure, Except.pure, Array.set!_eq_setIfInBounds, bounds]

/-- Every other original cell, including an out-of-range read, stays the same.
    The hash table uses its existing link to this exact dense position. -/
theorem other_index (cells : Array (Option Value)) (i j : Nat) (incoming : Value) (different : i ≠ j) :
    ((cells.set! i none).set! i (some incoming))[j]? = cells[j]? := by
  simp [Array.set!_eq_setIfInBounds, different]

end Vive.Std.HashSetReplace
