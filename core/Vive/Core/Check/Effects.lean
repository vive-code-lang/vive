-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.SlotEffects
import Vive.Core.IR.Operands.Fold

/-! Loan protection during slot transfer. The `slotEffects` tactic reduces
    a concrete operation to the ordered checks on its operands. -/
namespace Vive.Core
open Check

scoped macro "slotEffects" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  (dsimp only [Check.effect,Check.transfer,inline,Operation.traverse] $[$loc]?
   <;> try simp only [Option.mapM,Operation.runBind,Operation.runPure] $[$loc]?
   <;> try simp only [StateT.run,id,pure_bind,bind_assoc] $[$loc]?))

attribute [local simp] requireExclusive requireFresh requireAvailable

/-- While a scoped value keeps a view slot live, the checker admits no edge
    that drops the slot, moves it in either direction, or opens a new slice into it. -/
theorem Check.held_view_excludes_transfer (p : Program) (d : Proc) (s : Array SlotState)
    (cursor root other : Nat) (start count : Arg)
    (held : s[cursor]? = some (ScopedRecords.onExit root true)) (next : Live × Live) :
    effect p d s (.drop root) ≠ .ok next ∧ effect p d s (.move root other) ≠ .ok next ∧
    effect p d s (.move other root) ≠ .ok next ∧ effect p d s (.openSlice root other start count) ≠ .ok next := by
  have retained := ScopedRecords.live_protects held
  cases hr : requireState d s root true <;> cases ho : requireState d s other true <;>
    cases lo : SlotState.hasLoan s other <;>
    slotEffects <;> simp [hr, ho, retained, lo, bind, Except.bind, pure, Except.pure, throw]

/-- Any nested path of live word views keeps its owner unavailable for a
    write, transfer or drop. The guard is the ordinary machine admission
    used before a checked call or either arm of a join. -/
theorem Check.borrowed_word_backing (p : Program) (d : Proc) (s : Check.Live)
    (root child other : Nat) (path : BorrowPath s root child) (index value : Arg)
    (edges : Check.Live × Check.Live) :
    Check.effect p d s (.store root index value) ≠ .ok edges ∧
    Check.effect p d s (.move root other) ≠ .ok edges ∧
    Check.effect p d s (.drop root) ≠ .ok edges := by
  have held := path.protects_root
  cases read : requireState d s root true <;>
    slotEffects <;> simp [read, held, bind, Except.bind, pure, Except.pure, throw]

/-- A retained buffer cannot be reserved, exchanged, filled or written from a
    read-only slice. The retaining slot can have several possible origins. -/
theorem Check.retained_buffer_excludes_writes (p : Program) (d : Proc) (s : Live)
    (holder root source item : Nat) (state : SlotState) (found : s[holder]? = some state)
    (ownsLoan : state.retains root = true) (first stop : Arg) (edges : Live × Live) :
    effect p d s (.reserve root stop) ≠ .ok edges ∧
    effect p d s (.exchange root first item) ≠ .ok edges ∧
    effect p d s (.copyFromSlice root first stop source) ≠ .ok edges ∧
    effect p d s (.fillRange root (some first) stop item) ≠ .ok edges ∧
    effect p d s (.fillRange root none stop item) ≠ .ok edges := by
  have held : SlotState.hasLoan s root = true :=
    Array.any_eq_true'.mpr ⟨state, Array.mem_of_getElem? found, ownsLoan⟩
  cases ready : requireState d s root true <;>
    slotEffects <;> simp [ready, held, bind, Except.bind, pure, Except.pure, throw]

end Vive.Core
