-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Init

/-! The live cell selection of a native reservation. Compact cursors
retain a prefix and an unread suffix. Sparse stores select
only marked positions when their population is positive. -/
namespace Vive.C.Resources

inductive Kind where
  | buffer
  | compact
  | slots
  deriving Repr,DecidableEq,Inhabited

def Kind.cType : Kind → String
  | .buffer => "vv_buffer"
  | .compact => "vv_compact"
  | .slots => "vv_slots"

inductive Phase where
  | buffer
  | compact (read kept : Nat)
  | slots (used : Option Nat) (flags : List Bool)
  deriving Repr,DecidableEq,Inhabited

def Phase.kind : Phase → Kind
  | .buffer => .buffer
  | .compact .. => .compact
  | .slots .. => .slots

structure Storage where
  pointer : Option Nat
  capacity : Nat
  len : Nat
  phase : Phase
  deriving Repr,DecidableEq,Inhabited

def Storage.kind (s : Storage) := s.phase.kind

def Storage.cleared (s : Storage) : Storage :=
  ⟨none,0,0,match s.phase with | .slots .. => .slots none [] | k => k⟩

/-- The buffer loop consumes len. The cursor and occupancy loops use private indices. -/
def Storage.atFree (s : Storage) (loop : Bool) :=
  if loop && s.kind == .buffer then {s with len := 0} else s

def marked {α} : List Bool → List α → List α
  | b :: bs,x :: xs => if b then x :: marked bs xs else marked bs xs
  | _,_ => []

/-- Positions in increasing order. The destructor visits this sequence backwards. -/
def Storage.select (s : Storage) (xs : List α) : List α :=
  match s.phase with
  | .buffer => xs.take s.len
  | .compact read kept => xs.take kept ++ (xs.take s.len).drop read
  | .slots _ flags => if s.len = 0 then [] else marked flags (xs.take s.capacity)

def Storage.readable (s : Storage) (extent : Nat) : Bool :=
  s.len ≤ s.capacity && s.capacity < 2^64 && (s.capacity == 0 || s.pointer.isSome) &&
    match s.phase with
    | .buffer => s.len ≤ extent
    | .compact read kept => s.len ≤ extent && kept ≤ read && read ≤ s.len
    | .slots used flags => s.len == 0 || (used.isSome && s.capacity ≤ extent && s.capacity ≤ flags.length)

structure Allocation where
  pointer : Option Nat
  capacity : Nat
  deriving Repr,DecidableEq,Inhabited

def Storage.allocation (s : Storage) := Allocation.mk s.pointer s.capacity
abbrev Retire := Storage → Option (Storage × Allocation)
def retire (s : Storage) := some (s.cleared,s.allocation)

@[simp] theorem Storage.retirement (s : Storage) (loop : Bool) : retire (s.atFree loop) = retire s := by
  unfold atFree
  split <;> rfl

theorem marked_map (bs : List Bool) (xs : List α) (f : α → β) :
    marked bs (xs.map f) = (marked bs xs).map f := by
  induction bs generalizing xs with
  | nil => cases xs <;> rfl
  | cons b bs ih => cases xs <;> cases b <;> simp [marked,ih]

theorem Storage.select_map (s : Storage) (xs : List α) (f : α → β) :
    s.select (xs.map f) = (s.select xs).map f := by
  cases h : s.phase <;> simp [select,h,←List.map_take,←List.map_drop,marked_map]
  split <;> rfl

end Vive.C.Resources
