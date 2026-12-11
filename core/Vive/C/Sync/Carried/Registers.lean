-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Algebra
import Vive.C.Sync.Carried.Parser
import Vive.C.Sync.Lock.Memory
import Vive.C.Sync.Lock.Bindings

/-! The generated helpers copy the complete element object, inspect the pointer, length and capacity only at an inline buffer operation, and pass integer handles to the provider. Registers distinguish a carried value from an enclosing descriptor even when the payload itself is a buffer. Each symbolic register has a type-independent interpretation. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}

inductive Name
  | num (w : UInt64)
  | ptr
  | key
  deriving DecidableEq, Repr

structure Input (α : Type) where
  data : UInt64
  handle : UInt64
  item : α

def Input.number (x : Input α) : Name → UInt64
  | .ptr => x.data | .key => x.handle | .num n => n

inductive Register (W α : Type)
  | num (w : W)
  | desc (v : Buffer W)
  | item (n : α)
  | absent
  deriving DecidableEq, Repr

def Register.map (f : W → X) (g : α → β) : Register W α → Register X β
  | .num n => .num (f n)
  | .desc d => .desc (d.map f)
  | .item x => .item (g x)
  | .absent => .absent

abbrev Frame W α := Slots (Register W α) Unit
abbrev Cursor W α := Native.Cursor (Register W α) Unit
abbrev Head W α := Native.Head (Register W α) Unit
abbrev Exit W α := Return (Register W α) Unit

def rename (f : W → X) (g : α → β) : Map (Register W α) Unit (Register X β) Unit := ⟨Register.map f g,id⟩
def Input.bind (x : Input α) := rename x.number (fun _ : Unit => x.item)
def Input.event (x : Input α) := Event.rename x.number (fun _ : Unit => x.item)

private def algebra (num : UInt64 → W) : Algebra (Register W α) Unit :=
  ⟨.num ∘ num,fun _ => .absent,fun _ _ => .absent,fun _ _ => .absent,fun _ _ _ => none⟩

def symbolic : Algebra (Register Name Unit) Unit := algebra .num
def concrete (α : Type) : Algebra (Register UInt64 α) Unit := algebra id

theorem Input.preserves (x : Input α) : Preserves x.bind symbolic (concrete α) := by
  refine ⟨fun _ => rfl,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro _ _ _ _ h; cases h

def num (n : W) : Cell (Register W α) Unit := .word (.num n)
def item (x : α) : Cell (Register W α) Unit := .word (.item x)
def buf (v : Buffer W) : Cell (Register W α) Unit := .word (.desc v)

def readNum (xs : Frame W α) (i : Nat) := match Lock.read xs i with | some (.num v) => some v | _ => none
def readDesc (xs : Frame W α) (i : Nat) := match Lock.read xs i with | some (.desc v) => some v | _ => none
def readItem (xs : Frame W α) (i : Nat) := match Lock.read xs i with | some (.item v) => some v | _ => none

end Vive.C.Sync.Carried
