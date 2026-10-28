import Vive.Values.ExclusiveSliceBounds
import Vive.Values.Reference.Machine

/-! Execute the checked, generated mutable-child exchange worker over arbitrary
    resident values and allocator state. `inspect` binds the proof to a real
    checker result without accepting a projected or partially matching CFG. -/
namespace TypedSplit.MachineWorker
open Vive.Values Vive.Values.Reference Vive.Values.Reference.Machine

private def code : Array Instr := #[
  .step (.cmp .lt (.reg 3) (.reg 2)) 1 4,
  .step (.bin .add 5 (.reg 1) (.reg 3)) 2 2,
  .step (.exchange 0 (.reg 5) 4) 3 4,
  .ret true, .ret false]

inductive Body : List Instr → Prop where
  | checked : Body code.toList

def inspect : (xs : List Instr) → Option (PLift (Body xs))
  | [.step (.cmp .lt (.reg 3) (.reg 2)) 1 4,
     .step (.bin .add 5 (.reg 1) (.reg 3)) 2 2,
     .step (.exchange 0 (.reg 5) 4) 3 4, .ret true, .ret false] => some ⟨.checked⟩
  | _ => none

private theorem Body.list_eq {xs : List Instr} (body : Body xs) : xs = code.toList := by
  cases body
  rfl

private theorem exactCode {d : CheckedProc} (body : Body d.code.toList) : d.code = code :=
  Array.toList_inj.mp body.list_eq

def arguments (cap : Nat) (cells : Array Value) (first count i : UInt64) (item : Value) : Slots :=
  #[some (.buffer cap cells), some (.word first), some (.word count), some (.word i), some item]

def registers (cap : Nat) (cells : Array Value) (first count i : UInt64)
    (item : Value) (pos : Option Value) : Slots := arguments cap cells first count i item ++ #[pos]

private theorem entered (d : CheckedProc) (oneLocal : d.decl.locals.length = 1)
    (cap cells first count i item) :
    frame d (arguments cap cells first count i item) =
      ⟨d, 0, registers cap cells first count i item none⟩ := by
  unfold frame entrySlots
  rw [oneLocal]
  rfl

/-- A root returns its complete frame. A nested worker resumes the original
    caller edge after writing the formal results back into the caller's slots. -/
def afterReturn (p : Checked) (policy : RunPolicy) (fuel : Nat) (stack : List Continuation)
    (ok : Bool) (slots : Slots) (mem : Memory) : Result (Stop × Memory) := match stack with
  | [] => .ok (.returned ok slots, mem)
  | k :: rest =>
    let restored := restoreArgs k.caller.slots k.args (restoreParents k.parents slots)
    exec p policy fuel {k.caller with pc := if ok then k.yes else k.no, slots := restored} rest mem

private theorem guardRun (policy : RunPolicy) (mem : Memory) (cap cells first count i item) :
    let s := registers cap cells first count i item none
    runOp policy s mem (.cmp .lt (.reg 3) (.reg 2)) = .ok ⟨decide (i < count), s, mem⟩ := rfl

private theorem addRun (policy : RunPolicy) (mem : Memory) (cap cells first count i item) :
    runOp policy (registers cap cells first count i item none) mem (.bin .add 5 (.reg 1) (.reg 3)) =
      .ok ⟨true, registers cap cells first count i item (some (.word (first+i))), mem⟩ := rfl

/-- A refused local index does not reach the backing. The complete starting
    frame, replacement and allocator state are returned on the error edge. -/
theorem refused (p : Checked) (policy : RunPolicy) (d : CheckedProc) (body : Body d.code.toList)
    (oneLocal : d.decl.locals.length = 1) (stack : List Continuation)
    (mem : Memory) (cap : Nat) (cells : Array Value) (first count i : UInt64) (item : Value)
    (outside : ¬ i < count) (fuel : Nat) :
    let s := registers cap cells first count i item none
    exec p policy (fuel+2) (frame d (arguments cap cells first count i item)) stack mem =
      afterReturn p policy fuel stack false s mem := by
  dsimp only
  rw [entered d oneLocal]
  cases stack <;> simp [afterReturn, exec, advance, exactCode body, code, guardRun, outside,
    bind, pure, Except.bind, Except.pure]

/-- The successful four-instruction path replaces the addressed resident and
    returns that exact value in the caller's item slot. No allocator state changes. -/
theorem accepted (p : Checked) (policy : RunPolicy) (d : CheckedProc) (body : Body d.code.toList)
    (oneLocal : d.decl.locals.length = 1) (stack : List Continuation)
    (mem : Memory) (cap : Nat) (cells : Array Value) (first count i size : UInt64) (item : Value)
    (extent : size.toNat = cells.size) (fits : first.toNat + count.toNat ≤ size.toNat)
    (localIndex : i < count) (fuel : Nat) :
    let pos := first.toNat + i.toNat
    have inside : pos < cells.size := by have := UInt64.lt_iff_toNat_lt.mp localIndex; dsimp [pos]; omega
    exec p policy (fuel+4) (frame d (arguments cap cells first count i item)) stack mem =
      afterReturn p policy fuel stack true (registers cap (cells.set pos item inside) first count i
        cells[pos] (some (.word (first+i)))) mem := by
  dsimp only
  obtain ⟨address, bound⟩ := ExclusiveSlices.translated_index fits localIndex
  have inside : first.toNat+i.toNat < cells.size := by omega
  let addressed := registers cap cells first count i item (some (.word (first+i)))
  have put : runOp policy addressed mem (.exchange 0 (.reg 5) 4) = .ok ⟨true,
      registers cap (cells.set (first.toNat+i.toNat) item inside) first count i
        cells[first.toNat+i.toNat] (some (.word (first+i))), mem⟩ := by
    rw [exchange_buffer_at (show liveAt addressed 0 = .ok (.buffer cap cells) from rfl)
      (show readArg addressed (.reg 5) = .ok (first+i) from rfl)
      (show liveAt addressed 4 = .ok item from rfl)]
    simp only [IndexedBuffer.exchange, address, dif_pos inside]
    rfl
  dsimp [addressed] at put
  rw [entered d oneLocal]
  cases stack <;> simp [afterReturn, exec, advance, exactCode body, code, guardRun, addRun, put, localIndex,
    bind, pure, Except.bind, Except.pure]

end TypedSplit.MachineWorker
