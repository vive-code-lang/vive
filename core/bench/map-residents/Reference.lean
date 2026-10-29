-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Values.Reference.Primitive

namespace Vive.Values.MapResidents
open Reference

/-- Registers for the real slots.take/put steps in a visit. The index is a
    word register, just as it is after the library's slots.find. -/
def frame (n : Nat) (cells : Array (Option Value)) (held : Option Value) (index : UInt64) : Slots :=
  #[some (.indexed n cells), held, some (.word index)]

theorem take_resident (n : Nat) (cells : Array (Option Value)) (index : UInt64) (resident : Value)
    (found : cells[index.toNat]? = some (some resident)) :
    runOp policy (frame n cells none index) mem (.stake 0 (.reg 2) 1) =
      .ok ⟨true, frame (n-1) (cells.set! index.toNat none) (some resident) index, mem⟩ := by
  simp [runOp, frame, readIndexed, readArg, liveAt, found, bind, Except.bind, pure, Except.pure]

/-- An escaping visit must expose an empty table position. This is a real
    read of occupancy. Keeping a physically full bitmap requires a proof that
    this observation is unreachable or a way to materialize the vacant state. -/
theorem open_is_vacant (n : Nat) (cells : Array (Option Value)) (index : UInt64) (held : Value)
    (inside : index.toNat < cells.size) :
    let s := frame (n-1) (cells.set! index.toNat none) (some held) index
    runOp policy s mem (.shas 0 (.reg 2)) = .ok ⟨false,s,mem⟩ := by
  simp [runOp, frame, readIndexed, readArg, liveAt, inside, bind, Except.bind, pure, Except.pure]

/-- The put consumes the visitor's chosen value, including its original key
    and hash, and restores exactly one occupancy. All other cells survive. -/
theorem restore_resident (n : Nat) (cells : Array (Option Value)) (index : UInt64) (replacement : Value)
    (inside : index.toNat < cells.size) (occupied : 0 < n) :
    runOp policy (frame (n-1) (cells.set! index.toNat none) (some replacement) index) mem
      (.sput 0 (.reg 2) 1) =
    .ok ⟨true,frame n (cells.set! index.toNat (some replacement)) none index,mem⟩ := by
  have count : n-1+1 = n := by omega
  simp [runOp, frame, readIndexed, readArg, liveAt, inside, count, bind, Except.bind, pure, Except.pure]

/-- The native candidate may keep a cell in place only while its owner is
    hidden. The two logical states differ observably at every occupied index. -/
theorem resident_is_present (n : Nat) (cells : Array (Option Value)) (index : UInt64) (v : Value)
    (found : cells[index.toNat]? = some (some v)) :
    let s := frame n cells none index
    runOp policy s mem (.shas 0 (.reg 2)) = .ok ⟨true,s,mem⟩ := by
  simp [runOp, frame, readIndexed, readArg, liveAt, found, bind, Except.bind, pure, Except.pure]

private def duty (id : Nat) (tag : UInt64) : Value := .record [.owner id #[tag, tag ^^^ 90]]
private def bucket (key : UInt64) (value : Value) : Value := .record [.word 53,.word key,value]

/-- Run the existing destructor as well as the two table operations. Both
    deferred and closed refusal keep the original owned allocation. On a
    successful replacement the old duty settles once before the new resident. -/
def releaseTrace (replaced deferred : Bool) : Result (Bool × Array Nat × Nat) := do
  let index : UInt64 := 1
  let key : UInt64 := 42
  let old := duty 17 3
  let newDuty := duty 23 64
  let cells : Array (Option Value) := #[none, some (bucket key old), none]
  let m : Memory := { held := if replaced then 7 else 5 }
  let take ← runOp {} (frame 1 cells none index) m (.stake 0 (.reg 2) 1)
  let openView ← runOp {} take.slots take.mem (.shas 0 (.reg 2))
  let original ← liveAt take.slots 1
  let chosen := if replaced then bucket key newDuty else original
  let incoming := take.slots.set! 1 chosen
  let restored ← runOp {} incoming take.mem (.sput 0 (.reg 2) 1)
  let present ← runOp {} restored.slots restored.mem (.shas 0 (.reg 2))
  let m := if replaced then release old restored.mem else restored.mem
  let terminal := release (← liveAt restored.slots 0) m
  return (if deferred then openView.ok else present.ok, terminal.released, terminal.held)

end Vive.Values.MapResidents

#print axioms Vive.Values.MapResidents.take_resident
#print axioms Vive.Values.MapResidents.open_is_vacant
#print axioms Vive.Values.MapResidents.restore_resident
#print axioms Vive.Values.MapResidents.resident_is_present

def main : IO Unit := do
  for (replaced,deferred,expected) in [
      (false,true,(false,#[17],0)), (false,false,(true,#[17],0)),
      (true,false,(true,#[17,23],0))] do
    let actual ← IO.ofExcept (Vive.Values.MapResidents.releaseTrace replaced deferred)
    unless actual == expected do throw (IO.userError s!"unexpected exit: {repr actual}")
    IO.println (repr actual)
