-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Exchange.Dense
import Vive.Core.Reference.Primitive

/-! Sparse exchange works on a single field of an occupied product.
The membership byte controls whether the typed cell is accessed.
Updating the field preserves every bit of the occupancy mask. -/
namespace Vive.C.Exchange
open Core.Reference (Value)
abbrev Rows := Array (Option Value)

structure Directory.Models (d : Directory) (rows : Rows) : Prop where
  size : d.cap = rows.size
  marks : ∀ i (h : i < rows.size), d.used i = rows[i].isSome

theorem Directory.Models.has (match_ : Directory.Models d rows) (i : Nat) :
    d.has i = rows[i]?.join.isSome := by
  by_cases hi : i < rows.size
  · simpa [Directory.has,match_.size,hi] using match_.marks i hi
  · rw [getElem?_neg rows i hi]; simp [Directory.has,match_.size,hi]

def member (rows : Rows) (f i : Nat) : Option Value :=
  match rows[i]?.join with
  | some (.record fields) => fields[f]?
  | _ => none

def members (rows : Rows) (f : Nat) (item : Value) := offered (member rows f) (some item)

def editable (rows : Rows) (i f : Nat) :=
  ∀ v, rows[i]?.join = some v → ∃ fields, v = Value.record fields ∧ f < fields.length

def edit (rows : Rows) (i f : Nat) (v : Value) : Option (Rows × Value) :=
  match rows[i]?.join with
  | some (.record xs) => some (rows.set! i (.some (.record (xs.set f v))),xs[f]!)
  | _ => none

theorem in_rows {rows : Rows} (old : rows[i]?.join = some r) : i < rows.size := by
  by_cases h : i < rows.size
  · exact h
  · rw [getElem?_neg rows i h] at old; cases old

theorem mask_edit (action : edit rows i f v = some (out,y)) :
    out.size = rows.size ∧ ∀ k : Nat, out[k]?.join.isSome = rows[k]?.join.isSome := by
  unfold edit at action
  split at action <;> rename_i old
  · cases Option.some.inj action
    refine ⟨by simp,?_⟩
    intro k
    rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
    by_cases eq : i=k
    · subst k
      rw [if_pos rfl,if_pos (in_rows old),old]
      rfl
    · rw [if_neg eq]
  · cases action

/-- Membership remains valid for subsequent operations with the
unchanged used array and capacity. -/
theorem Directory.Models.edited (model : Directory.Models d rows) (action : edit rows i f v = some (out,y)) :
    Directory.Models d out := by
  obtain ⟨size,mask⟩ := mask_edit action
  refine ⟨model.size.trans size.symm,?_⟩
  intro k inside
  have from_ : k < rows.size := size ▸ inside
  rw [model.marks k from_]
  simpa [inside,from_] using (mask k).symm

theorem edit_contents {rows : Rows} (old : rows[i]?.join = some (.record fs)) (fit : f < fs.length) :
    members (rows.set! i (.some (.record (fs.set f v)))) f fs[f]! =
      members rows f v ∘ cross (some i) none := by
  funext k
  cases k with
  | none =>
    change some fs[f]! = member rows f i
    rw [member,old]; simp [fit]
  | some k =>
    by_cases refresh : i=k
    · subst k
      simp [cross,members,offered,member,Array.getElem?_setIfInBounds,Array.set!_eq_setIfInBounds,in_rows old,fit]
    · simp [cross,members,offered,member,Array.getElem?_setIfInBounds,Array.set!_eq_setIfInBounds,refresh,Ne.symm refresh]

def Ports.row (base other : Scalar.Place) (f : Nat) := Ports.mk base [Resources.memberName f] other

theorem Match.field (cert : Match ts ⟨base,ty,.field index f var⟩ b yes no) {rows : Rows}
    (read : Reads s index i) (live_ : Directory.Models (live base) rows) (fits : editable rows i.toNat f)
    (init : Backed (.row base var f) cert.words.paths project h (members rows f val)) :
    Agrees (.row base var f) cert.words.paths project (touched i.toNat none) yes no (b.run s live h) h
      ((edit rows i.toNat f val).map fun (rs,x) => members rs f x) := by
  obtain ⟨e,_,ok,rfl⟩ := cert
  let op := (Plan.mk base ty (.field index f var)).block e.leaves yes no
  let t := Ports.row base var f
  have cond : op.guard_.eval s live = some rows[i.toNat]?.join.isSome := by
    change Condition.eval s live (.present "vv_slots_has" base index) = _
    simp [Condition.eval,read,live_.has]
  cases old : rows[i.toNat]?.join with
  | none =>
    simp only [edit,old,Option.map]
    exact Block.refused (b := op) (by rw [cond,old]; rfl)
  | some x =>
    obtain ⟨fs,rfl,hi⟩ := fits x old
    simp only [edit,old,Option.map]
    apply Block.success (b := op) (by rw [cond,old]; rfl)
    rw [edit_contents old hi]
    have now : members rows f val i.toNat = some fs[f] := by
      change member rows f i.toNat = _
      rw [member,old]; simp [hi]
    exact init.transfers ok.once (t.here read) (t.there s) now rfl (.inl rfl) (.inr rfl)

end Vive.C.Exchange
