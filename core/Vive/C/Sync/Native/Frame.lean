-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Callback.Workers.Frame

/-! A private activation of parsed C has its label, automatic cells and a stack of ordinary callers. Each local’s physical address belongs to its frame. Pointer arguments borrow disjoint cells, copied back on return. A native call suspends the original stack while the host operates. A fork captures both child frames and keeps the parent suspended through the join. -/
namespace Vive.C.Sync.Native

open Callback.Workers (Code Program Mode Actual Arm Fork Call Return Cell Slots Store gather init retain isolated pass addresses width)
open Callback (Status)

structure Frame (W V : Type) where
  fn : Code
  pc : String
  cells : Slots W V
  deriving DecidableEq, Repr

def Frame.write (f : Frame W V) (after_ : Store W V) (target : String) :=
  {f with pc := target, cells := gather after_ f.fn.extent}

def Frame.ret (f : Frame W V) (tag : Status) : Return W V := ⟨tag,gather (init f.cells) (width f.fn.modes)⟩

def Frame.capture (f : Frame W V) (args : List Actual) : Option (Slots W V) :=
  if isolated (init f.cells) (addresses args) then pass (init f.cells) (addresses args) else none

def Frame.restore (f : Frame W V) (args : List Actual) (ret : Return W V) (target : String) : Option (Frame W V) :=
  (retain (init f.cells) (addresses args) ret.slots).map fun cells => f.write cells target

def start (fn : Code) (modes : List Mode) (args : Slots W V) : Option (Frame W V) :=
  if fn.modes = modes ∧ width modes = args.length then some ⟨fn,fn.syntax_.entry,gather (init args) fn.extent⟩ else none

def enter (p : Program) (sym : String) (modes : List Mode) (args : Slots W V) : Option (Frame W V) :=
  (Callback.Workers.find p sym).bind (start · modes args)

structure Saved (W V : Type) where
  frame : Frame W V
  call : Call
  deriving DecidableEq, Repr

abbrev Stack W V := List (Saved W V)

structure Cursor (W V : Type) where
  frame : Frame W V
  stack : Stack W V
  deriving DecidableEq, Repr

def Cursor.first (f : Frame W V) : Cursor W V := ⟨f,[]⟩

def back (k : Saved W V) (stack : Stack W V) (r : Return W V) :=
  (k.frame.restore k.call.args r (k.call.exit r.status)).map (Cursor.mk · stack)

structure Question (W V : Type) where
  saved : Saved W V
  stack : Stack W V
  args : Slots W V
  deriving DecidableEq, Repr

def Question.symbol (q : Question W V) := q.saved.call.symbol
def Question.modes (q : Question W V) := q.saved.call.args.map Actual.mode
def Question.answer (q : Question W V) (r : Return W V) := back q.saved q.stack r

structure Branch (W V : Type) where
  parent : Cursor W V
  gate : Fork
  left : Cursor W V
  right : Cursor W V
  deriving DecidableEq, Repr

def launch (p : Program) (f : Frame W V) (arm : Arm) : Option (Cursor W V) := do
  let args ← f.capture arm.args
  let active ← enter p arm.symbol (arm.args.map Actual.mode) args
  return Cursor.first active

def Branch.decline (s : Branch W V) : Cursor W V :=
  {s.parent with frame := {s.parent.frame with pc := s.gate.declined}}

def Branch.join (s : Branch W V) (l r : Return W V) : Option (Cursor W V) := do
  guard (l.status != .fault && r.status != .fault)
  let target := s.gate.next (l.status == .success) (r.status == .success)
  let mid ← s.parent.frame.restore s.gate.left.args l target
  let last ← mid.restore s.gate.right.args r target
  return {s.parent with frame := last}

inductive Head (W V : Type) where
  | ret (answer : Return W V)
  | pending (q : Question W V)
  | fork (site : Branch W V)
  deriving DecidableEq, Repr

abbrev Descriptor := Views.Descriptor
abbrev LiveHead := Head UInt64 Descriptor
abbrev TestHead := Head Callback.Workers.Term Nat

inductive Step (W V : Type) where
  | cont (pc : Cursor W V)
  | yielded (head : Head W V)

end Vive.C.Sync.Native
