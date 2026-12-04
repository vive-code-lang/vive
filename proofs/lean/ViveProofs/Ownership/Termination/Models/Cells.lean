-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Ownership.Termination.Models.Schema

/-!
# Decoding the argument and result roles of a library operation

A role has a typed carrier, encoding into a physical slot,
and a public fact describing precisely those encodings. A
borrowed role follows a reference to the encoded payload.
A sequence of roles determines a typed request tuple.
-/
namespace ViveProofs.Ownership.Termination.Models
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical.Owned
open ViveProofs.Expressions.Resources (Meaning)
open Results (Nominal Contract Profile Place Agrees)
open Ownership.Divergence (Busy)
open Exact.Paths (Walk Move Focus Outside)

variable {src : Meaning} {owner : Nominal}

open Results (Fact)

structure Cell where
  Ty : Type
  make : Ty → Option Value
  fact : Place → Fact Place
  valid : ∀ p s, (fact p).holds represented (Place.read s) ↔ ∃ x, p.read s = make x

def Cell.word : Cell where
  Ty := UInt64
  make v := some (.word v)
  fact p := ⟨p,.word .word⟩
  valid := by
    intro p s
    constructor
    · rintro ⟨x,h,_⟩
      exact ⟨x,h⟩
    · rintro ⟨x,h⟩
      exact ⟨x,h,Vive.Compiler.Correspondence.Lexical.Domain.contains_word x⟩

def Cell.vacant : Cell where
  Ty := Unit
  make _ := none
  fact p := ⟨p,.vacant⟩
  valid := by
    intro p s
    constructor
    · exact fun h => ⟨(),h⟩
    · exact fun ⟨_,h⟩ => h

def Cell.owns (name : String) (val : α → Value) (valid : ∀ v, represented (.named name) v ↔ ∃ x, v = val x) : Cell where
  Ty := α
  make x := some (val x)
  fact p := ⟨p,.nominal (.named name)⟩
  valid := by
    intro p s
    constructor
    · rintro ⟨v,h,r⟩
      obtain ⟨x,rfl⟩ := (valid v).mp r
      exact ⟨x,h⟩
    · rintro ⟨x,h⟩
      exact ⟨val x,h,(valid _).mpr ⟨x,rfl⟩⟩

def Cell.borrow (c : Cell) (live : ∀ x, (c.make x).isSome) : Cell where
  Ty := c.Ty
  make x := (c.make x).map Value.reference
  fact p := c.fact (.deref p)
  valid := by
    intro p s
    rw [c.valid]
    apply exists_congr
    intro x
    obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp (live x)
    simp only [h,Option.map_some,Place.read]
    unfold Results.targetOf
    split <;> simp_all

abbrev Vector := {b : Library.WordVector.Buffer // b.Valid}
def Cell.collection {α : Type} (name : String) (well : α → Prop) (raw : α → Value)
    (claim : ∀ v, represented (.named name) v ↔ ∃ x, well x ∧ v = raw x) : Cell :=
  Cell.owns name (fun (v : Subtype well) => raw v.val) (by
    intro v
    rw [claim]
    constructor
    · rintro ⟨b,h,eq⟩
      exact ⟨⟨b,h⟩,eq⟩
    · rintro ⟨⟨b,h⟩,eq⟩
      exact ⟨b,h,eq⟩)

def Cell.vec := Cell.collection vector Library.WordVector.Buffer.Valid Library.WordVector.Buffer.owner (fun _ => Iff.rfl)
def Cell.table := Cell.collection mapModel Library.WordMap.Table.Valid Library.WordMap.Table.owner (fun _ => Iff.rfl)
def Cell.ring := Cell.collection ringModel Library.WordDeque.Ring.Valid Library.WordDeque.Ring.owner (fun _ => Iff.rfl)
def Cell.keys := Cell.collection setModel Library.WordSet.Table.Valid Library.WordSet.Table.owner (fun _ => Iff.rfl)
def Cell.ringIter := Cell.collection ringIterModel Library.WordDeque.Ring.Valid Library.WordDeque.Into.owned (fun _ => Iff.rfl)
def Cell.ringDrain := Cell.collection ringDrainModel Library.WordDeque.Drain.Cursor.Valid Library.WordDeque.Drain.Cursor.owner (fun _ => Iff.rfl)
def Cell.tableIter := Cell.collection tableIterModel Library.WordMap.Iteration.Cursor.Ready (fun c => Library.WordMap.Iteration.Cursor.value c .into) (fun _ => Iff.rfl)
def Cell.tableDrain := Cell.collection tableDrainModel Library.WordMap.Iteration.Cursor.Ready (fun c => Library.WordMap.Iteration.Cursor.value c .drain) (fun _ => Iff.rfl)
def Cell.viewMap := Cell.table.borrow (fun _ => rfl)
def Cell.key := Cell.word.borrow (fun _ => rfl)

abbrev Fields := List Cell

def Data : Fields → Type
  | [] => Unit
  | c :: cs => c.Ty × Data cs

def emit : (fields : Fields) → Data fields → List (Option Value)
  | [],_ => []
  | c :: cs,values => c.make values.1 :: emit cs values.2

@[simp] theorem length (fs : Fields) (vs : Data fs) : (emit fs vs).length = fs.length := by
  induction fs <;> simp_all [emit]

def encoded (fs : Fields) (vs : Data fs) := (emit fs vs).toArray

def roles (mask : Nat → Bool) : Nat → Fields → Shape
  | _,[] => []
  | i,c :: cs =>
    let tail := roles mask (i+1) cs
    if mask i then [[c.fact (.slot i)]] :: tail else tail

@[simp] theorem roles_cons : Agrees (roles mask i (c :: cs)) represented s ↔
    (mask i → ∃ x, s[i]! = c.make x) ∧ Agrees (roles mask (i+1) cs) represented s := by
  cases active : mask i
  · simp [roles,active]
  · simp [roles,active,Agrees,Results.Profile.holds,Results.Format.holds,Results.Clause.holds,c.valid,Place.read]

def every : Nat → Bool := fun _ => true

def Match (mask : Nat → Bool) (s : Slots) (base : Nat) (cells : List (Option Value)) :=
  ∀ {i x}, cells[i]? = some x → mask (base+i) → s[base+i]! = x

private theorem matched {c : Cell} {value : c.Ty} (h : s[base]! = c.make value) (tail : Match every s (base+1) vs) :
    Match every s base (c.make value :: vs) := by
  intro i x hit _
  cases i with
  | zero => cases Option.some.inj hit; exact h
  | succ n => simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using tail (i := n) hit rfl

theorem recover (fs : Fields) (active : Agrees (roles every base fs) represented s) :
    ∃ vs, Match every s base (emit fs vs) := by
  induction fs generalizing base with
  | nil => exact ⟨(),fun h => by cases h⟩
  | cons c cs ih =>
    obtain ⟨head,rest⟩ := roles_cons.mp active
    obtain ⟨v,one⟩ := head rfl
    obtain ⟨tail,all⟩ := ih rest
    exact ⟨(v,tail),matched one all⟩

theorem decode {fs : Fields} (active : Agrees (roles every 0 fs) represented s) (size : s.size = fs.length) :
    ∃ vs, s = encoded fs vs := by
  obtain ⟨vs,all⟩ := recover fs active
  refine ⟨vs,Array.ext (by simp [encoded,size]) ?_⟩
  intro i h _
  have fit : i < (emit fs vs).length := by simpa [size] using h
  have got := all (getElem?_pos (emit fs vs) i fit) rfl
  rw [Nat.zero_add,getElem!_pos s i h] at got
  exact got

theorem supply (fs : Fields) (vs : Data fs) (all : Match mask s base (emit fs vs)) :
    Agrees (roles mask base fs) represented s := by
  induction fs generalizing base with
  | nil => exact emptySlots
  | cons c cs ih =>
    apply roles_cons.mpr
    refine ⟨fun h => ⟨vs.1,all (i := 0) rfl h⟩,ih vs.2 ?_⟩
    intro i x hit active
    have eq : base + (i+1) = base+1+i := by omega
    rw [←eq] at active ⊢
    exact all (i := i+1) hit active

end ViveProofs.Ownership.Termination.Models
