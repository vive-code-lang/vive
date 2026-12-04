-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Carried.Scenario
import Vive.C.Sync.Lock.Storage
import Vive.C.Sync.Lock.Run

/-! Physical backing storage for one transferable element. Creation reserves space for the declared C type. A successful lock or close receives a full buffer whose allocated cell contains the logical payload. Unlock can supply a newly edited value. Retain, release and refused acquisitions require no access to the element allocation. -/
namespace Vive.C.Sync.Carried

open Callback.Workers (Program Shape Mode Cell Slots Return Term)
open Lock (Buf Heap Choices)
open Native (Question)
open Lock (Buffer Request Reply Event)
open Core.Reference.Library.SharedCell (Operation)
open Callback.Workers (Map Algebra Preserves)
variable {α β W X : Type}
open Lock (IssuedAt Served)
variable {p : Program} {ty : TypeInfo} {r : Role} {d : Decision} {x : Input α} {h last : Heap α}
variable {e : Choices} {s : Scenario} {old : Buf} {bytes : UInt64}

def stored (h : Heap α) (x : Input α) := h.write x.data (some (some x.item))
def room (e : Choices) (x : Input α) (h : Heap α) := e.data = some x.data ∧ x.data ≠ 0 ∧ h.cells x.data = none
def readable (x : Input α) (h : Heap α) := x.data ≠ 0 ∧ h.cells x.data = some (some x.item)
def Scenario.backing (e : Choices) (x : Input α) (h : Heap α) : Scenario → Prop
  | .noBuffer => e.data = none
  | .noCell | .uninitialized | .created => room e x h
  | .locked .. | .closed => readable x h
  | .unlocked _ => x.data ≠ 0 ∧ ∃ v, h.cells x.data = some v
  | _ => True

def Scenario.ready (s : Scenario) (e : Choices) (x : Input α) (h : Heap α) (old : Buf) :=
  s.valid e.source x.handle ∧ s.has e.source h.shared x.handle x.values.full old ∧ s.backing e x h

def Scenario.final_ (s : Scenario) (e : Choices) (x : Input α) (h : Heap α) (old : Buf) :=
  let mid := {h with shared := s.table e.source h.shared x.handle x.values.full old}
  match s with
  | .created | .unlocked _ => stored mid x
  | .closed => mid.write x.data none
  | _ => mid

inductive Chain (bytes : UInt64) (header text : String) (e : Choices) : Heap α → List (Event UInt64 α) → Heap α → Prop
  | nil : Chain bytes header text e a [] a
  | next (send : Served header text e a event mid bytes) (rest : Chain bytes header text e mid xs k) :
      Chain bytes header text e a (event::xs) k

theorem Chain.append (first : Chain bytes header text e h xs mid) (more : Chain bytes header text e mid ys last) :
    Chain bytes header text e h (xs ++ ys) last := by
  induction first with
  | nil => exact more
  | next a _ ih => exact .next a (ih more)

variable (lib : Lock.Library header text)

theorem wrote (hit : h.cells x.data = some v) : Served header text e h x.values.put (stored h x) bytes :=
  ⟨_,Lock.Sized.written hit⟩

theorem took (hit : h.cells x.data = some (some x.item)) : Served header text e h x.values.take h bytes :=
  ⟨_,Lock.Sized.popped hit⟩

include lib

theorem exhausted (nz : 0 < bytes.toNat) (off : e.data = none) : Served header text e h (x.values.allocate false) h bytes :=
  ⟨_,Lock.Sized.exhausted lib nz off⟩

theorem fresh (nz : 0 < bytes.toNat) (safe : room e x h) :
    Chain bytes header text e h [x.values.allocate true,x.values.put] (stored h x) := by
  have elem : Served header text e h (x.values.allocate true) (h.write x.data (some none)) bytes :=
    ⟨_,Lock.Sized.allocated lib nz safe.1 safe.2.2 safe.2.1⟩
  refine .next elem (.next (wrote (Lock.Heap.written _)) ?_)
  unfold stored; rw [Lock.Heap.overwrite]; exact .nil

theorem dispose (has : readable x h) : Chain bytes header text e h [x.values.take,x.values.release] (h.write x.data none) :=
  .next (took has.2) (.next ⟨_,Lock.Sized.deallocated lib has.1 has.2⟩ .nil)

theorem recover (safe : room e x h) : Chain bytes header text e (stored h x) [x.values.take,x.values.release] h := by
  have ret := dispose (bytes := bytes) (e := e) lib (show readable x (stored h x) from ⟨safe.2.1,Lock.Heap.written _⟩)
  rw [stored,Lock.Heap.overwrite,Lock.Heap.restore safe.2.2] at ret
  exact ret

end Vive.C.Sync.Carried
