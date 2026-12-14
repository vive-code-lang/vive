-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases

/-! A physical scan stops one slot past the first resident in the suffix.
    Starting at or beyond the high-water mark leaves the cursor unchanged. -/
namespace Vive.Core.Reference.Library.SetScan
open Adapter
def first : List (Option α) → Nat × Option α
  | [] => (0,none)
  | some k :: _ => (1,some k)
  | none :: xs => let hit := first xs; (hit.1+1,hit.2)
theorem resident (xs : List (Option α)) : (first xs).2 = (xs.filterMap id).head? := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> first | rfl | exact ih
theorem bounded (xs : List (Option α)) : (first xs).1 ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => cases x <;> simp [first,ih]
theorem exhausted (xs : List (Option α)) (e : (first xs).2 = none) : (first xs).1 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => simp [first,ih e]
    | some k => cases e

theorem emitted (xs : List (Option α)) : xs.filterMap id = (first xs).2.toList ++
    (xs.drop (first xs).1).filterMap id := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> first | rfl | exact ih

theorem mapped (f : α → β) (xs : List (Option α)) :
    first (xs.map (Option.map f))=((first xs).1,(first xs).2.map f) := by
  induction xs with
  | nil => rfl
  | cons k xs ih => cases k <;> simp [first,ih]

structure Table where
  slots : List (Option Value)
  reserve : Nat
  dir : Value
  mask : UInt64
  free : UInt64
  fits : slots.length < UInt64.size
def Table.top (t : Table) := t.slots.length
def Table.count (t : Table) := (t.slots.filterMap id).length
def Table.backing (t : Table) := (t.slots ++ List.replicate t.reserve none).toArray
def Table.storage (t : Table) := Value.indexed t.count t.backing
def Table.owner (t : Table) := Value.record [t.storage,t.dir,.word t.mask,.word t.top.toUInt64,.word t.free]

structure Request where
  t : Table
  start : UInt64
  mem : Memory
  policy : RunPolicy
def Request.at_ (x : Request) := x.start.toNat
def Request.rest (x : Request) := x.t.slots.drop x.at_
def Request.hit (x : Request) := first x.rest
def Request.stop (x : Request) := x.at_+x.hit.1
theorem Request.fits (x : Request) : x.stop < UInt64.size := by
  have h := bounded x.rest
  have b := x.t.fits
  have n : x.at_ < UInt64.size := UInt64.toNat_lt_size x.start
  simp only [stop,hit,rest,List.length_drop] at *
  omega
def Request.remaining (x : Request) := (x.rest.filterMap id).length
def Request.advance (x : Request) := {x with start:=x.stop.toUInt64}
theorem Request.left_fit (x : Request) : x.remaining < UInt64.size := by
  have n := List.length_filterMap_le (f:=id) x.rest
  have b := x.t.fits
  simp only [remaining,rest,List.length_drop] at *
  omega
theorem Request.present (x : Request) : x.hit.2.isSome = decide (x.remaining ≠ 0) := by
  unfold hit remaining; rw [resident];cases x.rest.filterMap id <;> simp
theorem Request.suffix (x : Request) :
    x.rest.filterMap id = x.hit.2.toList ++ x.advance.rest.filterMap id := by
  have e : x.advance.rest = x.rest.drop x.hit.1 := by
    simp only [rest,at_,advance,UInt64.toNat_ofNat_of_lt' x.fits,List.drop_drop];rfl
  rw [e]; exact emitted x.rest
theorem Request.step (x : Request) (h : x.hit.2.isSome) :
    x.remaining = x.advance.remaining + 1 := by
  have one : x.hit.2.toList.length=1 := by cases k:x.hit.2 <;> simp_all
  unfold remaining
  rw [x.suffix,List.length_append,one,Nat.add_comm]
theorem Request.finish (x : Request) (h : x.hit.2 = none) : x.stop = max x.at_ x.t.top := by
  unfold stop hit
  rw [exhausted x.rest h]
  simp only [rest,Table.top,List.length_drop];omega
def Request.frame (x : Request) (cursor : UInt64) (out : Option Value) : Slots :=
  #[some (.reference x.t.owner),some (.word cursor),out.map Value.reference]
def spec (x : Request) : Call :=
  ⟨x.frame x.start none,x.mem,x.policy,x.hit.1,x.hit.2.isSome,x.frame x.stop.toUInt64 x.hit.2,x.mem⟩

inductive Query where | seek | iter | remaining | next deriving DecidableEq
def Request.token (x : Request) : Value := .record [.word x.start, .word x.remaining.toUInt64]
def operation (kind : Query) (x : Request) : Call :=
  let src := some (Value.reference x.t.owner)
  let input := #[src,some x.token,none]
  let return_ (args : Slots) (ok : Bool) (out : Slots) : Call := ⟨args,x.mem,x.policy,x.hit.1,ok,out,x.mem⟩
  match kind with
  | .seek => spec x
  | .iter => return_ #[src,none] true #[src,some ({x with start:=0}:Request).token]
  | .remaining => return_ input true #[src,some x.token,some (.word x.remaining.toUInt64)]
  | .next => match x.hit.2 with
    | some v => return_ input true #[src,some x.advance.token,some (.reference v)]
    | none => return_ input false input

end Vive.Core.Reference.Library.SetScan
