-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.Partition.Guard
import Vive.Compiler.Correspondence.Tasks.Cells

namespace Vive.Compiler.Correspondence.Tasks.Reply
open Core Reference

/-- Unstarted or one of the four ordinary join outcomes. -/
inductive Edge where
  | denied
  | joined (left right : Bool)
  deriving DecidableEq

def Edge.pc (site : Parallel.Site) : Edge → Nat
  | .denied => site.unstarted
  | .joined x y => site.continuation x y

structure Frames where
  left : Slots
  right : Slots

inductive Atom where
  | left (slot : Nat)
  | right (slot : Nat)
  | word (v : UInt64)
  deriving DecidableEq

def Atom.get (x : Frames) : Atom → Option Reference.Value
  | .left slot => x.left[slot]!
  | .right slot => x.right[slot]!
  | .word value => Library.word value

/-- Slots of the incoming worker results. A left continuation
    that represents further launches carries an inherited status. -/
structure Layout where
  inherited : Option Nat
  first : List Nat
  second : List Nat

def Layout.marker (s : Layout) : Edge → Atom
  | .joined true true => s.inherited.elim (.word 0) .left
  | .joined true false => .word 1
  | .joined false true => .word 2
  | .joined false false => .word 3
  | .denied => .word 4

def Edge.takeLeft : Edge → Bool | .joined x _ => x | .denied => false

def Edge.takeRight : Edge → Bool | .joined _ y => y | .denied => false

def Layout.fields (s : Layout) (edge : Edge) :=
  s.first.map (fun i => if edge.takeLeft then Atom.left i else .word 0) ++
  s.second.map (fun i => if edge.takeRight then Atom.right i else .word 0)

def Layout.expected (s : Layout) (edge : Edge) := s.marker edge :: s.fields edge

def Layout.width (s : Layout) := 1 + s.first.length + s.second.length

@[simp] theorem Layout.size (s : Layout) : (s.expected edge).length = s.width := by
  simp only [expected,fields,width,List.length_cons,List.length_append,List.length_map]
  omega

/-- Copy existing results from either arm and zero-pad the
    missing values for an ordinary refusal or an unstarted job. -/
def Reports (values : Frames) (ports : List Nat) (expected : List Atom) (slots : Slots) :=
  ports.map (fun i => slots[i]?) = expected.map (fun x => some (x.get values))

theorem Reports.head (exact_ : Reports v (i :: ports) (x :: payload) slots) :
    slots[i]? = some (x.get v) := (List.cons.inj exact_).1

theorem Reports.tail (exact_ : Reports v (i :: ports) (x :: payload) slots) :
    Reports v ports payload slots := (List.cons.inj exact_).2

abbrev Matches (cells : Cells Atom) (ports : List Nat) (expected : List Atom) :=
  ports.map (fun i => cells[i]?.join) = expected.map some

theorem Matches.report (exact_ : Matches row ports result) (h : Tracks (Atom.get v) row slots) :
    Reports v ports result slots := by
  induction ports generalizing result with
  | nil => cases result <;> first | rfl | cases exact_
  | cons i is ih =>
    cases result with
    | nil => cases exact_
    | cons x xs => exact List.cons.injEq _ _ _ _ |>.mpr ⟨h.cell i x (List.cons.inj exact_).1, ih (List.cons.inj exact_).2⟩

/-- Build a symbolic return frame by recording the source slot
    of each value restored by the scheduler's join. -/
def initial (n : Nat) (site : Parallel.Site) : Edge → Cells Atom
  | .denied => Array.replicate n none
  | .joined .. => record (record (Array.replicate n none) site.left.slots .left) site.right.slots .right

def reassembled (v : Frames) (site : Parallel.Site) (slots : Slots) : Edge → Slots
  | .denied => slots
  | .joined .. => restoreArgs (restoreArgs slots site.left.slots v.left) site.right.slots v.right

theorem assembled (size : slots.size = n) :
    Tracks (Atom.get v) (initial n site edge) (reassembled v site slots edge) := by
  have seed : Tracks (Atom.get v) (Array.replicate n none) slots := Tracks.empty size
  cases edge
  · exact seed
  · exact (seed.recorded Atom.left (fun _ => rfl)).recorded Atom.right (fun _ => rfl)

end Vive.Compiler.Correspondence.Tasks.Reply
