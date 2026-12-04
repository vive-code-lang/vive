-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Route
import ViveProofs.Renderer.Views.Paint.State

/-! Overlay the three cursors and the last sample in their actual
    C word objects. Remaining cells retain their original contents. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open C.Views.Counted (operand)
open Renderer.Workers (WordVal)
variable {w : C.Views.Worker} {p : Plan} (c : Check w p) {s : C.Views.Slots}

def wordValue (x : UInt64) := some (C.Views.Value.word x)

structure Cells where
  read : UInt64
  write : UInt64
  laps : UInt64
  sample : Option C.Views.Value

def Cells.value (t : Cells) : Port → Option C.Views.Value
  | .read => wordValue t.read
  | .write => wordValue t.write
  | .laps => wordValue t.laps
  | .sample => t.sample

def Cells.set (t : Cells) (u : Port) (x : UInt64) :=
  match u with
  | .read => {t with read := x}
  | .write => {t with write := x}
  | .laps => {t with laps := x}
  | .sample => {t with sample := wordValue x}

private theorem selected (t : Cells) (i j : Port) :
    (t.set j x).value i = if i = j then wordValue x else t.value i := by cases i <;> cases j <;> rfl

def atSlot (t : Cells) (i : Nat) (default_ : Option C.Views.Value) :=
  (owner c.index i).elim default_ t.value

def board (s : C.Views.Slots) (t : Cells) : C.Views.Slots :=
  Array.ofFn (n := s.size) fun i => atSlot c t i.val s[i.val]

@[simp] theorem size_board : (board c s t).size = s.size := Array.size_ofFn

theorem found (ok : i < s.size) : (board c s t)[i]? = some (atSlot c t i s[i]) := by simp [board,ok]

private theorem at_ (ok : owner c.index i = some x) : c.index x = i := by
  have h := List.find?_some ok
  exact eq_of_beq h

theorem retain (t : Cells) (h : ∀ u, s[c.index u]? = some (t.value u)) : board c s t = s := by
  apply Array.ext (size_board c)
  intro i l r
  simp only [board,Array.getElem_ofFn]
  unfold atSlot
  cases pick : owner c.index i
  · rfl
  · rename_i x
    have can := h x
    rw [at_ c pick] at can
    exact (Array.getElem?_eq_some_iff.mp can).2.symm

private theorem changed (t : Cells) (v) (u : Port) :
    atSlot c (t.set u x) i v = if i=c.index u then wordValue x else atSlot c t i v := by
  unfold atSlot
  by_cases eq : i = c.index u
  · subst i
    simp [c.unique,selected]
  · rw [if_neg eq]
    cases h : owner c.index i
    · rfl
    · rename_i key
      have diff : key ≠ u := fun e => eq ((at_ c h).symm.trans (congrArg c.index e))
      simp [selected,diff]

structure Inputs (j : Job) (s : C.Views.Slots) : Prop where
  view : readView s c.view = some j.view
  read : readWord s (c.index .read) = some j.src
  write : readWord s (c.index .write) = some j.dst
  laps : readWord s (c.index .laps) = some j.laps
  size : w.vars.length ≤ s.size
  order : p.down = j.down

variable {c} (a : Inputs c j s) (t : Cells)
include a

theorem Inputs.bound (u : Port) : c.index u < s.size := Nat.lt_of_lt_of_le (number_bound (c.number u)) a.size

theorem Inputs.descriptor : readView (board c s t) c.view = some j.view := by
  have h := a.view
  unfold readView at *
  have room : c.view < s.size := by
    split at h
    · rename_i _ eq
      exact (Array.getElem?_eq_some_iff.mp eq).1
    · contradiction
  simpa only [found c room,atSlot,c.separate,Option.elim_none,Array.getElem?_eq_getElem room] using h

def access (c : Check w p) (s : C.Views.Slots) (t : Cells) := lookup w.vars (board c s t)

theorem Inputs.readCell {u : Port} (ok : t.value u = wordValue x) :
    readWord (board c s t) (c.index u) = some x := by
  simp [readWord,found c (a.bound u),atSlot,c.unique,ok,wordValue]

theorem Inputs.get {u : Port} (ok : t.value u = wordValue x) (full : u ≠ .sample := by decide) :
    WordVal (access c s t) (operand (c.route.place p u)) x := cell (c.word u full) (a.readCell t ok)

theorem Inputs.put (u : Port) (x : UInt64) (fit : C.Views.Fits w.vars (c.index u) x) :
    putWord w.vars (board c s t) (c.route.place p u) x = some (board c s (t.set u x)) := by
  have room := a.bound u
  have store : putWord w.vars (board c s t) (c.route.place p u) x = some (Paint.slot (board c s t) (c.index u) x) := by
    simp [putWord,c.number u,room,fit.exact,Paint.slot,guard]
  rw [store]
  congr 1
  apply Array.ext (by simp [Paint.slot])
  intro i l r
  by_cases hit : i=c.index u
  · simp [Paint.slot,board,hit,room,changed,wordValue]
  · simp [Paint.slot,board,Array.getElem_set,Array.setIfInBounds,room,hit,Ne.symm hit,changed,wordValue]

theorem Inputs.writePort (u : Port) (x : UInt64) (full : u ≠ .sample := by decide) :
    putWord w.vars (board c s t) (c.route.place p u) x = some (board c s (t.set u x)) :=
  a.put t u x (fun on => (full (c.full u on).1).elim)

end ViveProofs.Renderer.Views.Relocate
