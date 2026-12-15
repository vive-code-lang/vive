-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Mapping.Route
import ViveProofs.Renderer.Views.Paint.State

/-! Overlay the counters, sample and optional capture on the entry frame. -/
namespace ViveProofs.Renderer.Views.ByteCopy
open Vive C.Views C.Views.Copy
open Paint (slot)
variable {s : Slots} {n : Nat}

def atom (x : UInt64) := some (C.Views.Value.word x)

structure Locals where
  read : UInt64
  written : UInt64
  sample : Option C.Views.Value
  capture : Option C.Views.Value

def Locals.at (t : Locals) (n i : Nat) (v : Option C.Views.Value) :=
  if i=n+1 then atom t.read else if i=n+2 then atom t.written
  else if i=n+3 then t.sample else if i=n+4 then t.capture else v

def cells (n : Nat) (s : Slots) (t : Locals) :=
  Array.ofFn (n := s.size) fun i => t.at n i.val s[i.val]

@[simp] theorem size_cells : (cells n s t).size = s.size := Array.size_ofFn

theorem found (ok : i < s.size) : (cells n s t)[i]? = some (t.at n i s[i]) := by
  simp [cells,ok]

theorem before (early : i < n+1) : (cells n s t)[i]? = s[i]? := by
  by_cases ok : i < s.size
  · rw [found ok,Array.getElem?_eq_getElem ok]
    simp [Locals.at, show i≠n+1 by omega,show i≠n+2 by omega,show i≠n+3 by omega,show i≠n+4 by omega]
  · rw [Array.getElem?_eq_none (by simp; omega),Array.getElem?_eq_none (by omega)]

section
variable (space : n+3 < s.size) (t : Locals)
include space

theorem rd : readWord (cells n s t) (n+1) = some t.read := by
  simp [readWord,found (by omega : n+1 < s.size),Locals.at,atom]

theorem wr : readWord (cells n s t) (n+2) = some t.written := by
  simp [readWord,found (by omega : n+2 < s.size),Locals.at,atom]

theorem sample (h : t.sample = atom b) : readWord (cells n s t) (n+3) = some b := by
  simp [readWord,found (by omega : n+3 < s.size),Locals.at,h,atom]

end

private theorem write (key : word? vars p = some j) (room : j < s.size)
    (same : ∀ i v, u.at n i v = if i=j then atom x else t.at n i v) :
    putWord vars (cells n s t) p x = some (cells n s u) := by
  rw [Paint.storeSlot key (by simp [room])]
  congr 1
  apply Array.ext (by simp [slot])
  intro i l r
  have live : i < s.size := by simpa using r
  by_cases hit : i=j
  · simp [slot,cells,hit,room,same,atom]
  · simp [slot,cells,Array.getElem_set,Array.setIfInBounds,room,hit,Ne.symm hit,same,atom]

theorem writeRd (key : word? vars p = some (n+1)) (space : n+3 < s.size) (t : Locals) (x : UInt64) :
    putWord vars (cells n s t) p x = some (cells n s {t with read := x}) := by
  apply write key (by omega)
  intro i v
  by_cases h : i=n+1 <;> simp [Locals.at,h]

theorem writeWr (key : word? vars p = some (n+2)) (space : n+3 < s.size) (t : Locals) (x : UInt64) :
    putWord vars (cells n s t) p x = some (cells n s {t with written := x}) := by
  apply write key (by omega)
  intro i v
  by_cases h : i=n+2 <;> simp [Locals.at,h]

theorem writeSample (key : word? vars p = some (n+3)) (space : n+3 < s.size) (t : Locals) (x : UInt64) :
    putWord vars (cells n s t) p x = some (cells n s {t with sample := atom x}) := by
  apply write key (by omega)
  intro i v
  by_cases h : i=n+3 <;> simp [Locals.at,h]

theorem captured (space : n+4 < s.size) (t : Locals) (h : t.capture = atom b) : readWord (cells n s t) (n+4) = some b := by
  simp [readWord,found space,Locals.at,h,atom]

theorem writeCapture (key : word? vars p = some (n+4)) (room : n+4 < s.size) (t : Locals) (x : UInt64) :
    putWord vars (cells n s t) p x = some (cells n s {t with capture := atom x}) := by
  apply write key room
  intro i v
  by_cases h : i=n+4 <;> simp [Locals.at,h]

end ViveProofs.Renderer.Views.ByteCopy
