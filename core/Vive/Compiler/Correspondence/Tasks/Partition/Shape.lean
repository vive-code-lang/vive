-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Body

namespace Vive.Compiler.Correspondence.Tasks.Partition
open Core Reference

/-- The helper receives the remaining editable root, an unsigned
    pivot and n other arguments. Two locals hold the extent and tail.
    The next dispatcher receives both views followed by the rest of
    the original arguments. -/
def arguments (n : Nat) := [0,0] ++ List.range' 2 n

def windows (forward : Bool) (n : Nat) : List CallWindow :=
  let lower (i : Nat) : CallWindow := ⟨i,.lit 0,.reg 1⟩
  let upper (i : Nat) : CallWindow := ⟨i,.reg 1,.reg (2+n+1)⟩
  if forward then [upper 0, lower 1] else [lower 0, upper 1]

def code (target : String) (forward : Bool) (n : Nat) : List Instr :=
  [.step (.len (2+n) 0) 1 1,
   .step (.cmp .le (.reg 1) (.reg (2+n))) 2 5,
   .step (.bin .sub (2+n+1) (.reg (2+n)) (.reg 1)) 3 3,
   .step (.call target [] (arguments n) (windows forward n)) 4 5,
   .ret true,.ret false]

abbrev Certificate (proc : CheckedProc) (target : String) (forward : Bool) (n : Nat) :=
  Library.Body proc (code target forward n) 2

def certify? [DecidableEq Instr] (q : CheckedProc) (target : String) (forward : Bool) (n : Nat) :
    Option (PLift (Certificate q target forward n)) :=
  Library.body? q _ _

open Library (word)

abbrev view (span : ByteView) : Option Reference.Value := some (.byteView span)

def supplied (parent : ByteView) (pivot : UInt64) (rest : Slots) : Slots := #[view parent,word pivot] ++ rest

def work (parent : ByteView) (pivot : UInt64) (rest : Slots) (n tail : Option Reference.Value) :=
  supplied parent pivot rest ++ #[n,tail]

abbrev begin_ (parent : ByteView) (pivot : UInt64) (rest : Slots) := work parent pivot rest none none
abbrev measured (parent : ByteView) (pivot : UInt64) (rest : Slots) := work parent pivot rest (word parent.length.toUInt64) none
abbrev splitAt (parent : ByteView) (pivot : UInt64) (rest : Slots) :=
  work parent pivot rest (word parent.length.toUInt64) (word (parent.length.toUInt64 - pivot))

@[simp] theorem root_slot : (work parent pivot rest n t)[0]? = some (view parent) := by
  rw [work,supplied,Array.append_assoc,Array.getElem?_append_left (by simp)]
  rfl
@[simp] theorem pivot_slot : (work parent pivot rest n t)[1]? = some (word pivot) := by
  rw [work,supplied,Array.append_assoc,Array.getElem?_append_left (by simp)]
  rfl
@[simp] theorem length_slot : (work parent pivot rest n t)[2+rest.size]? = some n := by simp [work,supplied,←Array.append_assoc,Nat.add_sub_cancel_left]
@[simp] theorem tail_slot : (work parent pivot rest n t)[2+rest.size+1]? = some t := by simp [work,supplied,←Array.append_assoc,Nat.add_sub_cancel_left]

@[simp] theorem set_length : (work parent pivot rest n t).set! (2+rest.size) k = work parent pivot rest k t := by
  simp [work,supplied,Array.set!_eq_setIfInBounds,←Array.append_assoc,Nat.add_sub_cancel_left]
@[simp] theorem set_tail : (work parent pivot rest n t).set! (2+rest.size+1) k = work parent pivot rest n k := by
  simp [work,supplied,Array.set!_eq_setIfInBounds,←Array.append_assoc,Nat.add_sub_cancel_left]

theorem own_slots (has : VacantLocals q 2) :
    entrySlots q (supplied parent pivot rest) = begin_ parent pivot rest := by rw [entry_vacant_locals has]; rfl

@[simp] theorem read_root : readByteView (work parent pivot rest n t) 0 = .ok parent := by
  simp [readByteView,liveAt,bind,Except.bind,pure,Except.pure]
theorem read_length : readLength (work parent pivot rest n t) 0 = .ok parent.length := by
  simp [readLength,liveAt,bind,Except.bind,pure,Except.pure]

@[simp] theorem read_pivot : readArg (work parent pivot rest n t) (.reg 1) = .ok pivot := by
  simp [readArg,liveAt,bind,Except.bind,pure,Except.pure]
@[simp] theorem read_size : readArg (work parent pivot rest (word n) t) (.reg (2+rest.size)) = .ok n := by
  simp [readArg,liveAt,bind,Except.bind,pure,Except.pure]
@[simp] theorem read_tail : readArg (work parent pivot rest n (word t)) (.reg (2+rest.size+1)) = .ok t := by
  simp [readArg,liveAt,bind,Except.bind,pure,Except.pure]

end Vive.Compiler.Correspondence.Tasks.Partition
