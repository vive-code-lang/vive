-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SavedFrame
import Vive.Compiler.Correspondence.Lexical.PreparedFrame
import Vive.Compiler.Correspondence.Lexical.Writeback
import Vive.Compiler.Correspondence.Lexical.NestedSteps

/-! Symbolic continuations keep the caller's original places. Each
    reply shifts the suspended symbolic words with the active frame.
    Resuming the caller restores the returned arguments in order. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference
namespace Nested

structure Waiting where
  parent : CheckedProc
  child : CheckedProc
  pc : Nat
  args : List Nat
  windows : List CallWindow
  yes : Nat
  no : Nat
  state : State
  ready : FrameTransfer.ready parent.decl.slots.length child args

def Waiting.park (f : Waiting) (slots : Slots) (parents : List (Nat × ByteView)) :=
  Region.Reference.saved ⟨f.parent,f.pc,slots⟩ f.args parents f.yes f.no

def Waiting.next (r : Option Row) (f : Waiting) := {f with state := f.state.reply [] [] r}
def Waiting.restore (f : Waiting) (v : Bool) (s : State) :=
  Node.here (if v then f.yes else f.no) (FrameTransfer.resume f.state f.args (FrameTransfer.recover f.state f.args f.windows s))

abbrev Frames := List Waiting
def Frames.next (fs : Frames) (r : Option Row) := fs.map (Waiting.next r)
def tick (fs : Frames) := if fs.isEmpty then 1 else 0

inductive Held (root : CheckedProc) (v : Valuation) : Frames → CheckedProc → Saved → Prop where
  | root : Held root v [] root []
  | push (f : Waiting) (older : Held root v frames f.parent ks) (valid : f.state.Valid v slots f.parent.decl.slots.length)
      (restore : FrameTransfer.recovers slots f.args f.windows parents) :
      Held root v (f::frames) f.child (f.park slots parents :: ks)

theorem Held.tick (h : Held base v frames q stack) : Nested.tick frames = count stack 1 := by cases h <;> rfl

theorem Held.next (h : Held base v frames q stack) (mode : fitsReply r answer) :
    Held base (v.next answer) (frames.next r) q stack := by
  induction h with
  | root => exact .root
  | push f _ valid recovers ih => exact .push (f.next r) ih (valid.receive mode) recovers

structure Point where
  frames : Frames
  proc : CheckedProc
  node : Node

def Point.root (q : CheckedProc) (x : Node) := Point.mk [] q x
def Point.top (fs : Frames) (f : Waiting) (s : State) := Point.mk (f::fs) f.child (.here 0 s)
def Point.next (fs : Frames) (q : CheckedProc) (d : Option Row → Node) (r : Option Row) :=
  Point.mk (fs.next r) q (d r)

end Nested

end Vive.Compiler.Correspondence.Lexical
